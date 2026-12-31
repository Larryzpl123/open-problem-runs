import Ctln.TriIneq
import Ctln.TriNet

namespace CTLN
namespace Tri

lemma log_lower (r : ℝ) (hr : 1 < r) : 2*((r-1)/(r+1)) ≤ Real.log r := by
  have := Real.le_log_one_add_of_nonneg (x := r - 1) (by linarith)
  rw [show 1 + (r-1) = r by ring, show r - 1 + 2 = r + 1 by ring] at this
  rw [← mul_div_assoc]; exact this

lemma log_ratio (A B : ℝ) (hB : 0 < B) (hAB : B ≤ A) : 2*(A-B)/(A+B) ≤ Real.log A - Real.log B := by
  have hA : 0 < A := by linarith
  have := Real.le_log_one_add_of_nonneg (x := (A-B)/B) (div_nonneg (by linarith) hB.le)
  rw [show 1 + (A-B)/B = A/B by field_simp; ring, Real.log_div hA.ne' hB.ne'] at this
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

/-- bounds on `log r` in terms of `sinh (log r) = (r - 1/r)/2` -/
lemma log_sinh (r σ : ℝ) (hr : 1 < r) (hσ : σ = (r - 1/r)/2) : σ - σ^3/4 ≤ Real.log r := by
  refine le_trans ?_ (log_lower r hr)
  set t := (r-1)/(r+1) with ht
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have e : σ * (1 - t^2) = 2*t := by rw [hσ, ht]; field_simp; ring
  have h1 : 0 < 1 - t^2 := by nlinarith
  have hσ0 : 0 < σ := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h h1.le; linarith
  have h2 : 2*t ≤ σ := by nlinarith [mul_pos hσ0 (pow_pos ht0 2)]
  have h3 : t^2 ≤ σ^2/4 := by nlinarith
  have := mul_le_mul_of_nonneg_left h3 hσ0.le
  nlinarith

set_option maxHeartbeats 1000000 in
lemma case_two (s σ q ℓ : ℝ) (hs : 0 < s) (hs1 : s ≤ 5657/2000) (hs8 : s^2 ≤ 8) (hσ0 : 0 < σ) (hσ3 : σ ≤ 3/10)
    (hq0 : 0 < q) (hq2 : q^2 = 1 + σ^2) (hℓσ : σ - σ^3/4 ≤ ℓ)
    (hcon : 367/250 ≤ s*σ*(2*2+1))
    (main : 2*(4*ℓ + 12*σ*q/(9 - s^2 + 10*σ^2)) + 6*ℓ ≤ Real.log ((3+s)/(3-s))) : False := by
  set L := Real.log ((3+s)/(3-s)) with hL
  set D := 9 - s^2 + 10*σ^2 with hD
  have hDpos : 0 < D := by rw [hD]; nlinarith only [hs8, sq_nonneg σ]
  have hσ3' : σ^3 ≤ σ := by nlinarith only [mul_pos hσ0 hσ0, sq_nonneg σ, hσ0, hσ3, mul_nonneg hσ0.le (sub_nonneg.mpr hσ3), mul_nonneg (mul_pos hσ0 hσ0).le (sub_nonneg.mpr hσ3)]
  have hlam : 0 ≤ σ - σ^3/4 := by linarith
  have hq1 : 1 + 2/5*σ^2 ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero hq0.le ?_
    rw [hq2]
    have h1 : σ^2 ≤ 1 := by nlinarith only [hσ0, hσ3]
    have h2 : σ^2*σ^2 ≤ 1*σ^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
    nlinarith only [h2, sq_nonneg σ]
  have hs9 : 9/10 ≤ s := by nlinarith
  have hσs : 367/1250 ≤ s*σ := by linarith
  have key := A2 s hs9 hs1
  rw [← hL] at key
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 367/1250/s := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have huσ : u ≤ σ := by rw [hu, div_le_iff₀ hs]; linarith
  have hsu : (367/1250:ℝ) = s*u := by rw [hu]; field_simp
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, D0 = 9 - s^2 + 10*u^2 := ⟨_, rfl⟩
  have hD0pos : 0 < D0 := by rw [hD0]; nlinarith [sq_nonneg u]
  have key2 : L * D0 < (14*u - 7/2*u^3)*D0 + 24*u*(1 + 2/5*u^2) := by
    rw [hsu] at key
    have hs5 : 0 < s^5 := by positivity
    refine lt_of_mul_lt_mul_right (a := s^5) ?_ hs5.le
    have e1 : L * D0 * s^5 = L * (s^3*((9-s^2)*s^2+10*(s*u)^2)) := by rw [hD0]; ring
    have e2 : ((14*u - 7/2*u^3)*D0 + 24*u*(1 + 2/5*u^2)) * s^5 = (14*(s*u)*s^2-7/2*(s*u)^3)*((9-s^2)*s^2+10*(s*u)^2)+24*(s*u)*(s^2+2/5*(s*u)^2)*s^2 := by
      rw [hD0]; ring
    rw [e1, e2]; exact key
  have mono : u*(1+2/5*u^2)*D ≤ σ*(1+2/5*σ^2)*D0 := by
    have e : σ*(1+2/5*σ^2)*D0 - u*(1+2/5*u^2)*D
        = (σ-u)*((9-s^2)*(1+2/5*(σ^2+σ*u+u^2)) - 10*(σ*u) + 4*σ^2*u^2) := by rw [hD0, hD]; ring
    have h1 : σ*u ≤ 9/100 := by nlinarith
    have h2 : 1 ≤ (9-s^2)*(1+2/5*(σ^2+σ*u+u^2)) := by
      have h5 : 1 ≤ 9 - s^2 := by linarith
      have h6 : 1 ≤ 1+2/5*(σ^2+σ*u+u^2) := by nlinarith [mul_pos hσ0 hu0, sq_nonneg σ, sq_nonneg u]
      nlinarith
    have h3 : 0 ≤ 4*σ^2*u^2 := by positivity
    have h4 := mul_nonneg (sub_nonneg.mpr huσ) (show 0 ≤ (9-s^2)*(1+2/5*(σ^2+σ*u+u^2)) - 10*(σ*u) + 4*σ^2*u^2 by linarith)
    linarith
  have hm1 : 14*u - 7/2*u^3 ≤ 14*σ - 7/2*σ^3 := by
    have e : 14*σ - 7/2*σ^3 - (14*u - 7/2*u^3) = (σ-u)*(14 - 7/2*(σ^2+σ*u+u^2)) := by ring
    have : 0 ≤ (σ-u)*(14 - 7/2*(σ^2+σ*u+u^2)) := mul_nonneg (sub_nonneg.mpr huσ) (by nlinarith)
    linarith
  have h5 : 24*u*(1 + 2/5*u^2)/D0 ≤ 24*σ*(1+2/5*σ^2)/D := by
    rw [div_le_div_iff₀ hD0pos hDpos]; linarith
  have h6 : L < (14*u - 7/2*u^3) + 24*u*(1 + 2/5*u^2)/D0 := by
    refine lt_of_mul_lt_mul_right (a := D0) ?_ hD0pos.le
    rw [add_mul, div_mul_cancel₀ _ hD0pos.ne']; exact key2
  have h7 : 24*σ*(1+2/5*σ^2)/D ≤ 2*(12*σ*q/D) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hDpos]
    have := mul_le_mul_of_nonneg_left hq1 hσ0.le
    linarith
  linarith

lemma case_three (m : ℝ) (hm3 : 3 ≤ m) (s σ q ℓ : ℝ) (hs : 0 < s) (hs1 : s ≤ 5657/2000) (hs8 : s^2 ≤ 8) (hσ0 : 0 < σ) (hσ3 : σ ≤ 3/10)
    (hq0 : 0 < q) (hq2 : q^2 = 1 + σ^2) (hℓσ : σ - σ^3/4 ≤ ℓ)
    (hcon : 367/250 ≤ s*σ*(2*m+1))
    (main : m*(4*ℓ + 12*σ*q/(9 - s^2 + 10*σ^2)) + 6*ℓ ≤ Real.log ((3+s)/(3-s))) : False := by
  have hm0 : 0 < m := by linarith
  set L := Real.log ((3+s)/(3-s)) with hL
  set D := 9 - s^2 + 10*σ^2 with hD
  have hDpos : 0 < D := by rw [hD]; nlinarith only [hs8, sq_nonneg σ]
  have hσ3' : σ^3 ≤ σ := by nlinarith only [mul_pos hσ0 hσ0, sq_nonneg σ, hσ0, hσ3, mul_nonneg hσ0.le (sub_nonneg.mpr hσ3), mul_nonneg (mul_pos hσ0 hσ0).le (sub_nonneg.mpr hσ3)]
  have hlam : 0 ≤ σ - σ^3/4 := by linarith
  have hq1 : 1 ≤ q := by
    by_contra h; push Not at h; nlinarith [mul_pos hσ0 hσ0]
  have hqD : 12*σ/D ≤ 12*σ*q/D := by
    rw [div_le_div_iff_of_pos_right hDpos]; nlinarith
  have main2 : m*(4*(σ-σ^3/4) + 12*σ/D) + 6*(σ-σ^3/4) ≤ L := by
    have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hℓσ (by norm_num : (0:ℝ) ≤ 4)) hqD) hm0.le
    linarith
  have hσ1 : σ ≤ 1/10 := by
    by_contra h; push Not at h
    have key := A3 s hs.le hs1
    rw [← hL] at key
    have hD1 : 0 < 91/10 - s^2 := by linarith
    have h1 : 3*(4*(σ-σ^3/4) + 12*σ/D) ≤ m*(4*(σ-σ^3/4) + 12*σ/D) :=
      mul_le_mul_of_nonneg_right hm3 (by positivity)
    have h2 : (6/5)/(91/10-s^2) ≤ 12*σ/D := by
      rw [div_le_div_iff₀ hD1 hDpos, hD]
      have : 0 ≤ (10*σ-1)*(9-s^2-σ) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h3 : 179/100 ≤ 18*(σ - σ^3/4) := by
      have : 0 ≤ (σ-1/10)*(18 - 9/2*(σ^2+σ/10+1/100)) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    have h4 : L < 179/100 + 18/5/(91/10-s^2) := by
      refine lt_of_mul_lt_mul_right (a := 91/10-s^2) ?_ hD1.le
      rw [add_mul, div_mul_cancel₀ _ hD1.ne']; exact key
    have h5 : 18/5/(91/10-s^2) = 3*((6/5)/(91/10-s^2)) := by ring
    linarith
  have key := B1 s σ hs.le hs1 hσ0.le hσ1
  rw [← hL, ← hD] at key
  have hG : 0 ≤ 2 - σ^2/2 + 6/D := by
    have : σ^2 ≤ 1 := by nlinarith
    have : 0 ≤ 6/D := by positivity
    linarith
  have h1 : (367/250 - s*σ)*(2 - σ^2/2 + 6/D) ≤ 2*m*(s*σ)*(2 - σ^2/2 + 6/D) :=
    mul_le_mul_of_nonneg_right (by linarith) hG
  have h2 := mul_le_mul_of_nonneg_left main2 hs.le
  have e1 : s*(m*(4*(σ-σ^3/4) + 12*σ/D) + 6*(σ-σ^3/4)) = 2*m*(s*σ)*(2 - σ^2/2 + 6/D) + s*(6*σ-3/2*σ^3) := by
    field_simp; ring
  have h3 : (367/250 - s*σ)*(2 - σ^2/2 + 6/D) + s*(6*σ-3/2*σ^3) ≤ s*L := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hDpos.le
  have e2 : ((367/250 - s*σ)*(2 - σ^2/2 + 6/D) + s*(6*σ-3/2*σ^3))*D
      = (367/250 - s*σ)*((2 - σ^2/2)*D + 6) + s*D*(6*σ-3/2*σ^3) := by field_simp
  rw [e2] at h4
  linarith


set_option maxHeartbeats 1000000 in
theorem real_ineq (m : ℕ) (hm : 2 ≤ m) (r s : ℝ) (hr : 1 < r) (hs : 0 < s) (hs8 : s^2 ≤ 8)
    (H : r^6 * (2*r^2+1-s*r) * ((2*r^2+1)^2 - s^2*r^2)^m * r^(4*m) = (r^2+2+s*r) * ((r^2+2)^2 - s^2*r^2)^m) :
    s * ((r - 1/r)/2) * (2*m+1) < 367/250 := by
  have hr0 : 0 < r := by linarith
  have hs1 : s ≤ 5657/2000 := by nlinarith
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hsr : 0 < s*r := mul_pos hs hr0
  have n1 : 0 < 2*r^2+1-s*r := by nlinarith [sq_nonneg (2*r - s/2), sq_nonneg (r-1)]
  have n2 : 0 < r^2+2+s*r := by positivity
  set A := (2*r^2+1)^2 - s^2*r^2 with hA
  set B := (r^2+2)^2 - s^2*r^2 with hB
  have hApos : 0 < A := by
    have : A = (2*r^2+1-s*r)*(2*r^2+1+s*r) := by rw [hA]; ring
    rw [this]; positivity
  have hAB : A - B = 3*(r^4-1) := by rw [hA, hB]; ring
  have hr4 : 1 < r^4 := one_lt_pow₀ hr (by norm_num)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ r^2 + 2 - s*r := by nlinarith [sq_nonneg (r - s/2)]
    have e : B = (r^2+2-s*r)*(r^2+2+s*r) := by rw [hB]; ring
    rw [e]; positivity
  have hBpos : 0 < B := by
    rcases hB0.eq_or_lt with h | h
    · rw [← h, zero_pow (by omega), mul_zero] at H
      have : 0 < r^6 * (2*r^2+1-s*r) * A^m * r^(4*m) := by positivity
      linarith
    · exact h
  set ℓ := Real.log r with hℓ
  have hlog := congrArg Real.log H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  set L := Real.log ((3+s)/(3-s)) with hL
  have h3s : 0 < 3 - s := by linarith
  have hN : Real.log (r^2+2+s*r) - Real.log (2*r^2+1-s*r) ≤ L := by
    rw [← Real.log_div n2.ne' n1.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ n1 h3s]
    have h1 : 0 ≤ r - 1 := by linarith
    nlinarith [mul_nonneg hs.le (sq_nonneg (r-1)), mul_nonneg h1 hr0.le]
  set σ := (r - 1/r)/2 with hσ
  set q := (r + 1/r)/2 with hq
  have hσ0 : 0 < σ := by
    have : 1/r < 1 := by rw [div_lt_one hr0]; exact hr
    rw [hσ]; linarith
  have hq2 : q^2 = 1 + σ^2 := by rw [hq, hσ]; field_simp; ring
  have hq0 : 0 < q := by rw [hq]; positivity
  set D := 9 - s^2 + 10*σ^2 with hD
  have hDpos : 0 < D := by rw [hD]; nlinarith [sq_nonneg σ]
  have hrat : 12*σ*q/D ≤ Real.log A - Real.log B := by
    have h1 := log_ratio A B hBpos (by linarith)
    have e1 : A + B = 2*r^2*D := by rw [hA, hB, hD, hσ]; field_simp; ring
    have e2 : A - B = 12*r^2*σ*q := by rw [hAB, hσ, hq]; field_simp; ring
    refine le_trans (le_of_eq ?_) h1
    rw [e1, e2]; field_simp
  have hℓσ : σ - σ^3/4 ≤ ℓ := log_sinh r σ hr hσ
  have hℓ0 : 0 < ℓ := Real.log_pos hr
  have main : m*(4*ℓ + 12*σ*q/D) + 6*ℓ ≤ L := by
    have := mul_le_mul_of_nonneg_left hrat hm0.le
    linarith
  -- `σ` is small
  have hσ3 : σ ≤ 3/10 := by
    have hLb : L ≤ 356/100 := by
      have h1 := log_le 82 (34) ((3+s)/(3-s)) (by norm_num) (by norm_num) (div_pos (by linarith) h3s)
      have h2 : (3+s)/(3-s) ≤ 34 := by rw [div_le_iff₀ h3s]; linarith
      push_cast at h1; linarith
    have h1 : 0 ≤ m*(12*σ*q/D) := by positivity
    have h2 : 14*ℓ ≤ L := by nlinarith
    have h3 := log_lower r hr
    have h4 : (r-1)/(r+1) ≤ 1272/10000 := by linarith
    rw [div_le_iff₀ (by linarith)] at h4
    have h5 : r ≤ 13/10 := by linarith
    have h6 : 10/13 ≤ 1/r := by rw [div_le_div_iff₀ (by norm_num) hr0]; linarith
    rw [hσ]; linarith
  by_contra hcon
  push Not at hcon
  rcases hm.eq_or_lt with h2 | h3
  · subst h2
    push_cast at hcon main
    exact case_two s σ q ℓ hs hs1 hs8 hσ0 hσ3 hq0 hq2 hℓσ hcon main
  · exact case_three m (by exact_mod_cast h3) s σ q ℓ hs hs1 hs8 hσ0 hσ3 hq0 hq2 hℓσ hcon main

/-! ### the closed form -/

lemma closed (a w l : ℂ) (ha : a^2 = 2) (hw : w ≠ 0) (hl : l = a*(w - w⁻¹)) (hl0 : l ≠ 0) (k : ℕ) :
    l^(2*k+1) * (TU l⁻¹ k).1 * (w^2+1) = w^2*(a*w+1)*(2*w^2-1)^k + (1 - a*w⁻¹)*(2*(w⁻¹)^2-1)^k ∧
    l^(2*k+1) * (TU l⁻¹ k).2 * (w^2+1) = w^2*(a*w+1)*(1-(w⁻¹)^2)*(2*w^2-1)^k + (1 - a*w⁻¹)*(1-w^2)*(2*(w⁻¹)^2-1)^k := by
  have hv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hx : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
  have hl2 : l^2 = 2*(w^2 + (w⁻¹)^2 - 2) := by
    rw [hl]; linear_combination (w - w⁻¹)^2 * ha - 4*hv
  induction k with
  | zero =>
    simp only [TU, mul_zero, zero_add, pow_one, pow_zero, mul_one]
    constructor
    · have : l * (1 + l⁻¹) = l + 1 := by linear_combination hx
      rw [this, hl]
      linear_combination (-a*w)*hv
    · rw [hl]
      linear_combination (a*w*(w*w⁻¹ - 1) + w*w⁻¹ + 1)*hv
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : l^(2*(k+1)+1) = l^(2*k+1)*l^2 := by ring
    have hx2 : l^2 * l⁻¹^2 = 1 := by rw [← mul_pow, hx, one_pow]
    simp only [TU]
    constructor
    · have : l^(2*(k+1)+1) * ((1 + l⁻¹^2) * (TU l⁻¹ k).1 + 2*l⁻¹^2*(TU l⁻¹ k).2) * (w^2+1)
          = (l^2+1)*(l^(2*k+1) * (TU l⁻¹ k).1 * (w^2+1)) + 2*(l^(2*k+1) * (TU l⁻¹ k).2 * (w^2+1)) := by
        rw [e]; linear_combination (l^(2*k+1)*(w^2+1)*((TU l⁻¹ k).1 + 2*(TU l⁻¹ k).2))*hx2
      rw [this, h1, h2, hl2]; ring
    · have : l^(2*(k+1)+1) * ((TU l⁻¹ k).1 + l⁻¹^2*(TU l⁻¹ k).2) * (w^2+1)
          = l^2*(l^(2*k+1) * (TU l⁻¹ k).1 * (w^2+1)) + (l^(2*k+1) * (TU l⁻¹ k).2 * (w^2+1)) := by
        rw [e]; linear_combination (l^(2*k+1)*(w^2+1)*(TU l⁻¹ k).2)*hx2
      rw [this, h1, h2, hl2]
      have hv2 : w^2 * (w⁻¹)^2 = 1 := by rw [← mul_pow, hv, one_pow]
      rw [pow_succ, pow_succ]
      linear_combination (-2*(w^2*(a*w+1)*(2*w^2-1)^k) - 2*((1 - a*w⁻¹)*(2*(w⁻¹)^2-1)^k)) * 0 * hv2 + (2*(w^2*(a*w+1)*(2*w^2-1)^k) + 2*((1 - a*w⁻¹)*(2*(w⁻¹)^2-1)^k))*hv2

lemma exists_w (b : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ b = w - w⁻¹ ∧ 1 ≤ ‖w‖ := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (b^2+4) (n := 2) (by norm_num)
  have h1 : ((b+t)/2) * ((t-b)/2) = 1 := by linear_combination ht/4
  have h0 : (b+t)/2 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h0' : (t-b)/2 ≠ 0 := right_ne_zero_of_mul_eq_one h1
  rcases le_total 1 ‖(b+t)/2‖ with h | h
  · refine ⟨_, h0, ?_, h⟩
    rw [← eq_inv_of_mul_eq_one_right h1]; ring
  · refine ⟨-((t-b)/2), neg_ne_zero.mpr h0', ?_, ?_⟩
    · rw [inv_neg, ← eq_inv_of_mul_eq_one_left h1]; ring
    · rw [norm_neg]
      have h2 : ‖(b+t)/2‖ * ‖(t-b)/2‖ = 1 := by rw [← norm_mul, h1, norm_one]
      nlinarith [norm_nonneg ((t-b)/2), norm_pos_iff.mpr h0]

theorem tri_zero (m : ℕ) (hm : 1 ≤ m) (l : ℂ) (hl : l.re ≤ -(367/250)/(2*m+1)) : (TU l⁻¹ m).1 ≠ 0 := by
  intro hz
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hre : l.re < 0 := by
    refine lt_of_le_of_lt hl ?_
    rw [neg_div, neg_lt_zero]; positivity
  have hl0 : l ≠ 0 := by rintro rfl; simp at hre
  rcases hm.eq_or_lt with h1 | h2
  · -- `m = 1`: a cubic
    subst h1
    have hx : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
    have h3 : l^3 + l^2 + 3*l + 1 = 0 := by
      have h : l^3 * (TU l⁻¹ 1).1 = l^3 + l^2 + 3*l + 1 := by
        simp only [TU]
        linear_combination (l^2 + l*(l*l⁻¹+1) + ((l*l⁻¹)^2+(l*l⁻¹)+1) + 2*l*(l*l⁻¹+1))*hx
      rw [← h, hz, mul_zero]
    have hr := congrArg Complex.re h3
    have hi := congrArg Complex.im h3
    simp [pow_succ] at hr hi
    push_cast at hl
    set X := l.re; set Y := l.im
    have hX : X ≤ -(367/750) := by linarith
    have hi' : Y * (3*X^2 - Y^2 + 2*X + 3) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp hi' with h | h
    · rw [h] at hr; nlinarith [sq_nonneg X, sq_nonneg (X+1), mul_nonneg (sq_nonneg X) (neg_nonneg.mpr hre.le)]
    · have hY : Y^2 = 3*X^2 + 2*X + 3 := by linarith
      have : -8*X^3 - 8*X^2 - 8*X - 2 = 0 := by linear_combination hr + (3*X+1)*hY
      nlinarith [sq_nonneg X, sq_nonneg (X+1), mul_nonneg (sq_nonneg (2*X+1)) (neg_nonneg.mpr hre.le)]
  · set a : ℝ := Real.sqrt 2 with ha
    have ha2 : a^2 = 2 := Real.sq_sqrt (by norm_num)
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by norm_num)
    have hac : (a:ℂ)^2 = 2 := by exact_mod_cast ha2
    have hac0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    obtain ⟨w, hw0, hw, hw1⟩ := exists_w (l/a)
    have hlw : l = a*(w - w⁻¹) := by rw [← hw]; field_simp
    have hcl := (closed a w l hac hw0 hlw hl0 m).1
    rw [hz, mul_zero, zero_mul] at hcl
    set r := ‖w‖ with hr
    set X := w.re with hX
    set Y := w.im with hY
    have hr0 : 0 < r := by linarith
    have hrXY : r^2 = X^2 + Y^2 := by
      rw [hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hlre : l.re = a * X * (1 - 1/r^2) := by
      have : (w⁻¹).re = X / r^2 := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      rw [hlw, Complex.re_ofReal_mul, Complex.sub_re, this]; ring
    have hr1 : 1 < r := by
      rcases hw1.eq_or_lt with h | h
      · rw [← h] at hlre; norm_num at hlre; linarith
      · exact h
    have hfac : 0 < 1 - 1/r^2 := by
      have : 1 < r^2 := one_lt_pow₀ hr1 (by norm_num)
      have : 1/r^2 < 1 := by rw [div_lt_one (by positivity)]; exact this
      linarith
    have hX0 : X < 0 := by
      by_contra h; push Not at h
      have : 0 ≤ a*X*(1-1/r^2) := by positivity
      linarith
    set s := -(2*a*X)/r with hs
    have hsr : s*r = -(2*a*X) := by rw [hs]; field_simp
    have hs0 : 0 < s := by
      rw [hs]; apply div_pos _ hr0
      have := mul_neg_of_pos_of_neg ha0 hX0; linarith
    have hs2r : s^2*r^2 = 8*X^2 := by
      rw [← mul_pow, hsr]; linear_combination 4*X^2*ha2
    have hs8 : s^2 ≤ 8 := by
      have h1 : X^2 ≤ r^2 := by rw [hrXY]; nlinarith [sq_nonneg Y]
      have h2 : 0 < r^2 := by positivity
      by_contra h; push Not at h
      have := mul_lt_mul_of_pos_right h h2; linarith
    -- take norms
    have hv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    have eq1 : w^3*(a*w+1)*(2*w^2-1)^m*(w^2)^m = -((w-a)*(2-w^2)^m) := by
      have h1 : (w*(1 - a*w⁻¹)) = w - a := by linear_combination (-a:ℂ)*hv
      have h2 : (2*(w⁻¹)^2-1)^m * (w^2)^m = (2-w^2)^m := by
        rw [← mul_pow]; congr 1; linear_combination 2*(w*w⁻¹+1)*hv
      rw [← h1, ← h2]
      linear_combination (-(w*(w^2)^m)) * hcl
    have hns := congrArg Complex.normSq eq1
    rw [Complex.normSq_neg] at hns
    simp only [map_mul, map_pow] at hns
    have q0 : Complex.normSq w = r^2 := Complex.normSq_eq_norm_sq w
    have q1 : Complex.normSq (a*w+1) = 2*r^2+1-s*r := by
      rw [hsr, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.one_re, Complex.one_im]
      rw [hrXY]; linear_combination (X^2+Y^2)*ha2
    have q2 : Complex.normSq (w-a) = r^2+2+s*r := by
      rw [hsr, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [hrXY]; linear_combination ha2
    have w2r : (w^2).re = X^2 - Y^2 := by rw [pow_two, Complex.mul_re]; ring
    have w2i : (w^2).im = 2*X*Y := by rw [pow_two, Complex.mul_im]; ring
    have q3 : Complex.normSq (2*w^2-1) = (2*r^2+1)^2 - s^2*r^2 := by
      rw [hs2r, Complex.normSq_apply]
      have e1 : (2*w^2-1).re = 2*(X^2-Y^2) - 1 := by simp [w2r]
      have e2 : (2*w^2-1).im = 2*(2*X*Y) := by simp [w2i]
      rw [e1, e2, hrXY]; ring
    have q4 : Complex.normSq (2-w^2) = (r^2+2)^2 - s^2*r^2 := by
      rw [hs2r, Complex.normSq_apply]
      have e1 : (2-w^2).re = 2 - (X^2-Y^2) := by simp [w2r]
      have e2 : (2-w^2).im = -(2*X*Y) := by simp [w2i]
      rw [e1, e2, hrXY]; ring
    rw [q0, q1, q2, q3, q4] at hns
    have hfin := real_ineq m h2 r s hr1 hs0 hs8 (by rw [← hns]; ring)
    have e : s * ((r - 1/r)/2) = -l.re := by
      rw [hlre, hs]; field_simp
    rw [e] at hfin
    rw [le_div_iff₀ (by positivity)] at hl
    linarith

end Tri
end CTLN
