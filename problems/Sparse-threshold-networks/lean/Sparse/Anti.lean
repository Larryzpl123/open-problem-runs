import Sparse.Main

/-!
# Anticoncentration of Rademacher sums

`lo`: the Littlewood–Offord bound of Erdős, from Sperner's theorem.
`gauss_small`: a bound for many small weights, from a Gaussian average of cosines.
-/

open Finset BigOperators Real MeasureTheory ProbabilityTheory

namespace Sparse

set_option linter.deprecated false

variable {n : ℕ}

lemma cb_bound (k : ℕ) : k.centralBinom ^ 2 * (3 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h2 : ((k+1) ^ 2 * (3*k+1)) * ((k+1).centralBinom ^ 2 * (3*(k+1)+1)) ≤ ((k+1) ^ 2 * (3*k+1)) * 16 ^ (k+1) := by
      calc _ = ((k+1) * (k+1).centralBinom) ^ 2 * ((3*k+1) * (3*k+4)) := by ring
        _ = (4 * (2*k+1)^2 * (3*k+4)) * (k.centralBinom ^ 2 * (3*k+1)) := by
            rw [show (k+1) * (k+1).centralBinom = 2 * (2*k+1) * k.centralBinom from h]; ring
        _ ≤ (4 * (2*k+1)^2 * (3*k+4)) * 16 ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ (16 * ((k+1)^2 * (3*k+1))) * 16 ^ k := by
            refine Nat.mul_le_mul_right _ ?_; nlinarith
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

lemma mid_bound (m : ℕ) : (m.choose (m/2)) ^ 2 * m ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h := cb_bound k
    rw [Nat.centralBinom] at h
    rw [show 2 * k / 2 = k by omega, pow_mul]; norm_num
    refine le_trans (Nat.mul_le_mul_left _ (by omega)) h
  · have h := cb_bound (k+1)
    have e : (k+1).centralBinom = 2 * (2*k+1).choose k := by
      rw [Nat.centralBinom, show 2 * (k+1) = (2*k+1)+1 by ring, Nat.choose_succ_succ]
      have : (2*k+1).choose (k+1) = (2*k+1).choose k := Nat.choose_symm_half k
      rw [this]; ring
    rw [e] at h
    rw [show (2*k+1)/2 = k by omega, pow_succ 4, pow_mul]; norm_num
    rw [pow_succ 16] at h
    have : (2*k+1).choose k ^ 2 * (2*k+1) * 4 ≤ 16 ^ k * 4 * 4 := by
      calc _ ≤ (2 * (2*k+1).choose k) ^ 2 * (3 * (k+1) + 1) := by nlinarith [Nat.zero_le ((2*k+1).choose k ^ 2 * k), sq_nonneg ((2*k+1).choose k)]
        _ ≤ _ := by linarith
    omega

lemma mid_real (m : ℕ) (hm : 0 < m) : ((m.choose (m/2) : ℕ) : ℝ) ≤ 2 ^ m / √m := by
  have h : ((m.choose (m/2) : ℕ) : ℝ) ^ 2 * m ≤ 4 ^ m := by exact_mod_cast mid_bound m
  have p : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ (sqrt_pos.2 p)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, sq_sqrt p.le, ← pow_mul, mul_comm m 2, pow_mul]; norm_num; exact h

/-- Littlewood–Offord for one half-open interval. -/
lemma lo (w : Fin n → ℝ) (H : Finset (Fin n)) (hH : 0 < H.card) (s : ℝ) (hs : ∀ i ∈ H, s ≤ |w i|) (s0 : 0 < s) (c : ℝ) :
    ∑ y : V n, (if c ≤ fld w H y ∧ fld w H y < c + 2 * s then (1:ℝ) else 0) ≤ 2 ^ n / √H.card := by
  classical
  set φ : V n → Finset {i // i ∈ H} := fun y => univ.filter fun i => (y i = true ↔ 0 < w i) with hφ
  set val : Finset {i // i ∈ H} → ℝ := fun a => 2 * ∑ i ∈ a, |w i| - ∑ i ∈ H, |w i| with hval
  have fv : ∀ y, fld w H y = val (φ y) := by
    intro y
    simp only [hval, hφ, fld]
    rw [sum_filter, ← sum_coe_sort H, ← sum_coe_sort H, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have wi : w i ≠ 0 := fun e => by have := hs i i.2; rw [e, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne wi with h | h
    · rw [abs_of_neg h]; cases y i <;> simp [sg, not_lt.2 h.le]; ring
    · rw [abs_of_pos h]; cases y i <;> simp [sg, h]; ring
  set 𝒜 : Finset (Finset {i // i ∈ H}) := univ.filter fun a => c ≤ val a ∧ val a < c + 2 * s with h𝒜
  have anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset {i // i ∈ H})) := by
    intro a ha b hb hab hsub
    have ha := (mem_filter.1 (mem_coe.1 ha)).2; have hb := (mem_filter.1 (mem_coe.1 hb)).2
    obtain ⟨i, hi, hia⟩ := exists_of_ssubset (hsub.ssubset_of_ne hab)
    have : ∑ j ∈ insert i a, |w j| ≤ ∑ j ∈ b, |w j| :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hi hsub) fun _ _ _ => abs_nonneg _
    rw [sum_insert hia] at this
    have := hs i i.2; simp only [hval] at ha hb; linarith
  have sp := anti.sperner
  rw [Fintype.card_coe] at sp
  have fib : ∀ a : Finset {i // i ∈ H}, ∑ y : V n, (if φ y = a then (1:ℝ) else 0) * 2 ^ H.card = 2 ^ n := by
    intro a
    set x : V n := fun i => if h : i ∈ H then (if (⟨i, h⟩ ∈ a) then decide (0 < w i) else !decide (0 < w i)) else true with hx
    rw [← card_agree H x]
    refine sum_congr rfl fun y _ => ?_
    have : φ y = a ↔ ∀ i ∈ H, x i = y i := by
      rw [Finset.ext_iff]; simp only [hφ, mem_filter, mem_univ, true_and, Subtype.forall]
      refine forall_congr' fun i => forall_congr' fun h => ?_
      simp only [hx, h, dif_pos]
      by_cases h1 : (⟨i, h⟩ : {i // i ∈ H}) ∈ a <;> by_cases h2 : 0 < w i <;> cases y i <;> simp [h1, h2]
    simp only [this]
  have p2 : (0:ℝ) < 2 ^ H.card := by positivity
  calc ∑ y : V n, (if c ≤ fld w H y ∧ fld w H y < c + 2 * s then (1:ℝ) else 0)
      = ∑ y : V n, ∑ a ∈ 𝒜, (if φ y = a then (1:ℝ) else 0) := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_ite_eq, fv]; simp [h𝒜]
    _ = ∑ a ∈ 𝒜, 2 ^ n / 2 ^ H.card := by
        rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
        rw [eq_div_iff p2.ne', sum_mul]; exact fib a
    _ = 𝒜.card * (2 ^ n / 2 ^ H.card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ H.card / √H.card) * (2 ^ n / 2 ^ H.card) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans (by exact_mod_cast sp) (mid_real _ hH)
    _ = _ := by field_simp

/-- Littlewood–Offord for `[-R, R]`. -/
lemma lo_big (w : Fin n → ℝ) (H : Finset (Fin n)) (hH : 0 < H.card) (s : ℝ) (hs : ∀ i ∈ H, s ≤ |w i|) (s0 : 0 < s)
    (R : ℝ) (R0 : 0 ≤ R) (c : ℝ) :
    ∑ y : V n, (if |c + fld w H y| ≤ R then (1:ℝ) else 0) ≤ 2 ^ n * ((R / s + 1) / √H.card) := by
  set N := ⌊R / s⌋₊ + 1 with hN
  have hR : R / s < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hR' : R < N * s := by rwa [div_lt_iff₀ s0] at hR
  calc ∑ y : V n, (if |c + fld w H y| ≤ R then (1:ℝ) else 0)
      ≤ ∑ y : V n, ∑ j ∈ range N, (if (-R - c + j * (2*s)) ≤ fld w H y ∧ fld w H y < (-R - c + j * (2*s)) + 2 * s then (1:ℝ) else 0) := by
        refine sum_le_sum fun y _ => ?_
        split_ifs with h
        · rw [abs_le] at h
          set z := (c + fld w H y + R) / (2*s) with hz
          have z0 : 0 ≤ z := div_nonneg (by linarith [h.1]) (by linarith)
          have zN : z < N := by rw [hz, div_lt_iff₀ (by linarith)]; linarith [h.2]
          have hj : ⌊z⌋₊ ∈ range N := mem_range.2 ((Nat.floor_lt z0).2 zN)
          have e : c + fld w H y + R = z * (2*s) := by rw [hz]; field_simp
          have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le z0) (by linarith : (0:ℝ) ≤ 2*s)
          have f2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one z) (by linarith : (0:ℝ) < 2*s)
          refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => by split_ifs <;> norm_num) hj)
          rw [if_pos ⟨by linarith, by linarith⟩]
        · exact sum_nonneg fun j _ => by split_ifs <;> norm_num
    _ = ∑ j ∈ range N, ∑ y : V n, (if (-R - c + j * (2*s)) ≤ fld w H y ∧ fld w H y < (-R - c + j * (2*s)) + 2 * s then (1:ℝ) else 0) := sum_comm
    _ ≤ ∑ _j ∈ range N, 2 ^ n / √H.card := sum_le_sum fun j _ => lo w H hH s hs s0 _
    _ = N * (2 ^ n / √H.card) := by simp
    _ ≤ (R / s + 1) * (2 ^ n / √H.card) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hN]; push_cast; linarith [Nat.floor_le (div_nonneg R0 s0.le)]
    _ = _ := by ring

/-! ### Many small weights -/

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

lemma gauss_cos (z : ℝ) : ∫ g, cos (z * g) ∂γ = exp (-z ^ 2 / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) z
  rw [charFun_apply_real] at h
  have h2 := congrArg Complex.re h
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm] at h2
  · convert h2 using 1
    · refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [Complex.reCLM_apply]
      rw [show (z:ℂ) * (g:ℂ) * Complex.I = ((z * g : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    · rw [show ((z:ℂ) * ((0:ℝ):ℂ) * Complex.I - (((1:NNReal):ℝ):ℂ) * (z:ℂ) ^ 2 / 2) = ((-z ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_ofReal_re]
  · refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun g => ?_)
    rw [show (z:ℂ) * (g:ℂ) * Complex.I = ((z * g : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma gauss_exp (a : ℝ) (ha : -1 < a) :
    Integrable (fun g => exp (-(a * g ^ 2 / 2))) γ ∧ ∫ g, exp (-(a * g ^ 2 / 2)) ∂γ = (√(1 + a))⁻¹ := by
  have e : ∀ g : ℝ, gaussianPDFReal 0 1 g * exp (-(a * g ^ 2 / 2)) = (√(2 * π))⁻¹ * exp (-((1 + a) / 2) * g ^ 2) := by
    intro g; unfold gaussianPDFReal; push_cast
    rw [mul_one, mul_assoc, ← exp_add]; congr 2; ring
  have p : 0 < (1 + a) / 2 := by linarith
  constructor
  · rw [show γ = volume.withDensity (gaussianPDF 0 1) from gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have : (fun g => (gaussianPDF 0 1 g).toReal • exp (-(a * g ^ 2 / 2))) = fun g => (√(2 * π))⁻¹ * exp (-((1 + a) / 2) * g ^ 2) := by
      funext g; rw [toReal_gaussianPDF, smul_eq_mul, e]
    rw [this]; exact (integrable_exp_neg_mul_sq p).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_inv, ← sqrt_mul (by positivity)]
    congr 1; have := pi_pos; field_simp

lemma cos_sum (w : Fin n → ℝ) (B : Finset (Fin n)) (t : ℝ) : ∀ c : ℝ,
    ∑ y : V n, cos (t * (c + fld w B y)) = 2 ^ n * (cos (t * c) * ∏ i ∈ B, cos (t * w i)) := by
  induction B using Finset.induction_on with
  | empty => intro c; simp [fld]
  | insert j B hj ih =>
    intro c
    rw [step w hj (fun z => cos (t * (c + z))), ← sum_div, sum_add_distrib]
    simp only [← add_assoc]; rw [ih, ih, prod_insert hj]
    have : cos (t * (c + w j)) + cos (t * (c + -w j)) = 2 * (cos (t * c) * cos (t * w j)) := by
      rw [show t * (c + w j) = t * c + t * w j by ring, show t * (c + -w j) = t * c - t * w j by ring, cos_add, cos_sub]; ring
    linear_combination (2 ^ n * ∏ i ∈ B, cos (t * w i)) / 2 * this

lemma cos_le_exp' {u : ℝ} (h : |u| ≤ 1) : |cos u| ≤ exp (-(u ^ 2 / 4)) := by
  have b := cos_bound h
  have u2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  have e4 : |u| ^ 4 = (u ^ 2) ^ 2 := by rw [← sq_abs u]; ring
  rw [e4] at b
  have := add_one_le_exp (-(u ^ 2 / 4))
  rw [abs_le] at b ⊢
  constructor <;> nlinarith [b.1, b.2, sq_nonneg u]

lemma gauss_small (w : Fin n → ℝ) (B : Finset (Fin n)) (r G : ℝ) (r0 : 0 < r) (G0 : 0 < G)
    (hB : ∀ i ∈ B, |w i| ≤ r) (c : ℝ) :
    ∑ y : V n, (if |c + fld w B y| ≤ G * r then (1:ℝ) else 0)
      ≤ 2 ^ n * (2 * ((√(1 + nsq w B / (2 * (G * r) ^ 2)))⁻¹ + 1.5 * exp (-(G ^ 2 / 4)))) := by
  set R := G * r with hR
  have R0 : 0 < R := mul_pos G0 r0
  set a := nsq w B / (2 * R ^ 2) with ha
  have a0 : 0 ≤ a := div_nonneg (nsq_nonneg _ _) (by positivity)
  have e1 : exp (1/2) ≤ 2 := by
    rw [← le_log_iff_exp_le two_pos]; have := log_two_gt_d9; linarith
  obtain ⟨i1, v1⟩ := gauss_exp a (by linarith)
  obtain ⟨i2, v2⟩ := gauss_exp (-1/2) (by norm_num)
  have ic : ∀ z : ℝ, Integrable (fun g => cos (z * g)) γ := fun z =>
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun g => by rw [norm_eq_abs]; exact abs_cos_le_one _)
  have key : ∑ y : V n, exp (-((c + fld w B y) / R) ^ 2 / 2)
      ≤ 2 ^ n * ((√(1 + a))⁻¹ + 1.5 * exp (-(G ^ 2 / 4))) := by
    calc ∑ y : V n, exp (-((c + fld w B y) / R) ^ 2 / 2)
        = ∑ y : V n, ∫ g, cos ((c + fld w B y) / R * g) ∂γ := sum_congr rfl fun y _ => (gauss_cos _).symm
      _ = ∫ g, ∑ y : V n, cos ((c + fld w B y) / R * g) ∂γ := (integral_finset_sum _ fun y _ => ic _).symm
      _ ≤ ∫ g, 2 ^ n * (exp (-(a * g ^ 2 / 2)) + exp (-(G ^ 2 / 4)) * exp (-(-1/2 * g ^ 2 / 2))) ∂γ := by
          refine integral_mono (integrable_finset_sum _ fun y _ => ic _) ((i1.add (i2.const_mul _)).const_mul _) fun g => ?_
          have e : ∀ y : V n, cos ((c + fld w B y) / R * g) = cos (g / R * (c + fld w B y)) := fun y => by congr 1; ring
          simp only [e]; rw [cos_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_prod]
          refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (abs_cos_le_one _)).trans ?_
          by_cases hg : |g| ≤ G
          · have : ∏ i ∈ B, |cos (g / R * w i)| ≤ ∏ i ∈ B, exp (-((g / R * w i) ^ 2 / 4)) := by
              refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => cos_le_exp' ?_
              rw [abs_mul, abs_div, abs_of_pos R0, div_mul_eq_mul_div, div_le_one R0, hR]
              exact mul_le_mul hg (hB i hi) (abs_nonneg _) G0.le
            refine this.trans ?_
            rw [← exp_sum]
            have e2 : ∑ i ∈ B, -((g / R * w i) ^ 2 / 4) = -(a * g ^ 2 / 2) := by
              rw [ha, nsq, sum_div, sum_mul, sum_div, ← sum_neg_distrib]
              refine sum_congr rfl fun i _ => ?_
              field_simp; ring
            rw [e2]; have : 0 < exp (-(G ^ 2 / 4)) * exp (-(-1/2 * g ^ 2 / 2)) := by positivity
            linarith
          · push Not at hg
            have h1 : ∏ i ∈ B, |cos (g / R * w i)| ≤ 1 := prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _
            have h2 : 1 ≤ exp (-(G ^ 2 / 4)) * exp (-(-1/2 * g ^ 2 / 2)) := by
              rw [← exp_add]; apply one_le_exp
              have : G ^ 2 ≤ g ^ 2 := by rw [← sq_abs g]; exact pow_le_pow_left₀ G0.le hg.le 2
              linarith
            have : 0 < exp (-(a * g ^ 2 / 2)) := exp_pos _
            linarith
      _ = 2 ^ n * ((√(1 + a))⁻¹ + exp (-(G ^ 2 / 4)) * (√(1 + -1/2))⁻¹) := by
          rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul, v1, v2]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (√(1 + -1/2:ℝ))⁻¹ ≤ 1.5 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            exact le_sqrt_of_sq_le (by norm_num)
          have q := exp_pos (-(G ^ 2 / 4))
          nlinarith
  calc _ ≤ ∑ y : V n, 2 * exp (-((c + fld w B y) / R) ^ 2 / 2) := by
        refine sum_le_sum fun y _ => ?_
        split_ifs with h
        · have h1 : ((c + fld w B y) / R) ^ 2 ≤ 1 := by
            rw [← sq_abs, abs_div, abs_of_pos R0]; exact pow_le_one₀ (by positivity) ((div_le_one R0).2 h)
          have h2 : exp (-(1/2)) ≤ exp (-((c + fld w B y) / R) ^ 2 / 2) := exp_le_exp.2 (by linarith)
          have h3 : exp (1/2) * exp (-(1/2)) = 1 := by rw [← exp_add]; norm_num
          nlinarith [exp_pos (-(1/2):ℝ)]
        · positivity
    _ ≤ _ := by rw [← mul_sum]; nlinarith

end Sparse
