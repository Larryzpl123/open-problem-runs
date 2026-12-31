import Mathlib

/-! The ring part of the n / log n bound: a periodic solution of the hub equation is constant when `Re z ≤ -b`. -/
namespace CTLN.Ring
open Complex

/-- a periodic function which is bounded by `F` plus a fraction of a shifted copy -/
lemma bd_shift {X : ℤ → ℂ} {M : ℕ} (hM : 0 < M) (hX : ∀ x, X (x + M) = X x) {P : ℤ → Prop} {d : ℤ}
    (hP : ∀ x, P x → P (x + d)) (hPM : ∀ x, P (x + M) ↔ P x)
    {F q : ℝ} (hq : q < 1) (hq0 : 0 ≤ q) (h : ∀ x, P x → ‖X x‖ ≤ F + q * ‖X (x + d)‖) :
    ∀ x, P x → ‖X x‖ ≤ F / (1 - q) := by
  classical
  have hper : ∀ (n : ℤ) x, X (x + n * M) = X x ∧ (P (x + n * M) ↔ P x) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have e : x + ((n:ℤ) + 1) * M = (x + n * M) + M := by ring
      rw [e, hX, hPM]; exact ih x
    | pred n ih =>
      intro x
      have e : x + (-(n:ℤ)) * M = (x + (-(n:ℤ) - 1) * M) + M := by ring
      have := ih x
      rw [e, hX, hPM] at this; exact this
  have hmod : ∀ x, X (x % M) = X x ∧ (P (x % M) ↔ P x) := by
    intro x
    have := hper (x / M) (x % M)
    have e : x % M + x / M * M = x := by rw [mul_comm]; exact Int.emod_add_mul_ediv x M
    rw [e] at this; exact ⟨this.1.symm, this.2.symm⟩
  intro x0 hx0
  let S := (Finset.Ico (0:ℤ) M).filter P
  have hM' : (0:ℤ) < M := by exact_mod_cast hM
  have mem : ∀ x, P x → x % M ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩, (hmod x).2.2 hx⟩
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun x => ‖X x‖) ⟨_, mem x0 hx0⟩
  have hPm : P m := (Finset.mem_filter.1 hm).2
  have h1 : ∀ x, P x → ‖X x‖ ≤ ‖X m‖ := fun x hx => by
    have := hmax _ (mem x hx); rwa [(hmod x).1] at this
  have h2 := h m hPm
  have h3 := h1 _ (hP m hPm)
  have h4 : ‖X m‖ ≤ F / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  exact (h1 x0 hx0).trans h4

/-- the parametrisation `z = i√2 (w + 1/w)` with `|w| ≤ 1` -/
lemma param (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ z * w = I * (Real.sqrt 2 : ℝ) * (w ^ 2 + 1) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  let c : ℂ := z / (I * (Real.sqrt 2 : ℝ))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4) (n := 2) (by norm_num)
  have key : ∀ w : ℂ, w ^ 2 - c * w + 1 = 0 → z * w = I * (Real.sqrt 2 : ℝ) * (w ^ 2 + 1) := by
    intro w hw
    have : z = c * (I * (Real.sqrt 2 : ℝ)) := by
      simp only [c]; field_simp
    rw [this]; linear_combination (-(I * (Real.sqrt 2 : ℝ))) * hw
  have hp : ((c + r) / 2) * ((c - r) / 2) = 1 := by linear_combination (-1/4 : ℂ) * hr
  have h1 : ((c + r) / 2) ^ 2 - c * ((c + r) / 2) + 1 = 0 := by linear_combination (1/4 : ℂ) * hr
  have h1' : ((c - r) / 2) ^ 2 - c * ((c - r) / 2) + 1 = 0 := by linear_combination (1/4 : ℂ) * hr
  have hn : ‖(c + r) / 2‖ * ‖(c - r) / 2‖ = 1 := by rw [← norm_mul, hp, norm_one]
  by_cases h : ‖(c + r) / 2‖ ≤ 1
  · exact ⟨_, left_ne_zero_of_mul_eq_one hp, h, key _ h1⟩
  · refine ⟨_, right_ne_zero_of_mul_eq_one hp, ?_, key _ h1'⟩
    push_neg at h
    nlinarith [norm_nonneg ((c - r) / 2)]

/-- size of `w` when `Re z ≤ -b` -/
lemma w_small {z w : ℂ} {b : ℝ} (hb : 0 < b) (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1)
    (h : z * w = I * (Real.sqrt 2 : ℝ) * (w ^ 2 + 1)) (hz : z.re ≤ -b) :
    ‖w‖ * (1 + b / (2 * Real.sqrt 2)) ≤ 1 := by
  set ρ := ‖w‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hw0
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hn : normSq w = ρ ^ 2 := by rw [normSq_eq_norm_sq]
  have hz' : z = I * (Real.sqrt 2 : ℝ) * (w + w⁻¹) := by
    field_simp; linear_combination h
  have him : |w.im| ≤ ρ := abs_im_le_norm w
  have hre : z.re = Real.sqrt 2 * (w.im / ρ ^ 2 - w.im) := by
    rw [hz']; simp [inv_im, hn]; ring
  have h1 : 1 ≤ 1 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : b ≤ Real.sqrt 2 * (ρ * (1 / ρ ^ 2 - 1)) := by
    have h3 : b ≤ Real.sqrt 2 * ((-w.im) * (1 / ρ ^ 2 - 1)) := by
      rw [hre] at hz
      have : w.im / ρ ^ 2 - w.im = -((-w.im) * (1 / ρ ^ 2 - 1)) := by ring
      rw [this] at hz; linarith
    refine h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) hs.le)
    exact (neg_le_abs _).trans him
  have h4 : b * ρ ≤ Real.sqrt 2 * (1 - ρ ^ 2) := by
    have := mul_le_mul_of_nonneg_right h2 hρ0.le
    have e : Real.sqrt 2 * (ρ * (1 / ρ ^ 2 - 1)) * ρ = Real.sqrt 2 * (1 - ρ ^ 2) := by field_simp
    rwa [e] at this
  have h5 : b * ρ ≤ Real.sqrt 2 * (2 * (1 - ρ)) := by
    refine h4.trans (mul_le_mul_of_nonneg_left (by nlinarith) hs.le)
  have h6 : ρ * (b / (2 * Real.sqrt 2)) ≤ 1 - ρ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **The ring lemma.** -/
theorem ring_const {ℓ H : ℕ} (hℓ : 2 ≤ ℓ) (hH : 0 < H) {u : ℤ → ℂ} (hper : ∀ x, u (x + (ℓ * H : ℕ)) = u x)
    {z C : ℂ} {b : ℝ} (hb : 0 < b) (hz : z.re ≤ -b)
    (hbig : 6 ≤ (1 + b / (2 * Real.sqrt 2)) ^ (2 * ℓ - 1))
    (h : ∀ x : ℤ, z ^ 2 * u x + 2 * (2 * u x + u (x + 1) + u (x - 1))
      = C - z * (if (ℓ:ℤ) ∣ x then u x - u (x + 1) else 0)) :
    ∀ x, u x = C / (z ^ 2 + 8) := by
  obtain ⟨w, hw0, hw1, hw⟩ := param z
  have hsm := w_small hb hw0 hw1 hw hz
  set β := 1 + b / (2 * Real.sqrt 2) with hβ
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs2
  have hβ1 : 1 < β := by rw [hβ]; have : 0 < b / (2 * Real.sqrt 2) := by positivity
                         linarith
  set ρ := ‖w‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hw0
  have hρ1 : ρ < 1 := by nlinarith
  set s := w ^ 2 with hsdef
  have hs0 : s ≠ 0 := pow_ne_zero _ hw0
  have hsn : ‖s‖ = ρ ^ 2 := by rw [hsdef, norm_pow]
  have hsl : ‖s‖ < 1 := by rw [hsn]; nlinarith
  have h1s : 1 + s ≠ 0 := by
    intro h0
    have : s = -1 := by linear_combination h0
    rw [this] at hsl; simp at hsl
  -- z² s = -2 (1+s)²
  have hz2 : z ^ 2 * s = -2 * (1 + s) ^ 2 := by
    have : (z * w) ^ 2 = (I * (Real.sqrt 2 : ℝ) * (w ^ 2 + 1)) ^ 2 := by rw [hw]
    have e : (I * (Real.sqrt 2 : ℝ) * (w ^ 2 + 1)) ^ 2 = I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (w ^ 2 + 1) ^ 2 := by ring
    rw [e, I_sq, hs2c] at this
    rw [hsdef]; linear_combination this
  have h8 : z ^ 2 + 8 ≠ 0 := by
    intro h0
    -- then (1 - s)^2 ... : z² = -8 gives (1+s)² = 4 s, so s = 1
    have : (1 - s) ^ 2 = 0 := by linear_combination (1/2:ℂ) * hz2 - (1/2:ℂ) * s * h0
    have h1 : s = 1 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linear_combination -this
    rw [h1] at hsl; simp at hsl
  set c := C / (z ^ 2 + 8) with hc
  let M := ℓ * H
  have hM : 0 < M := Nat.mul_pos (by omega) hH
  let v : ℤ → ℂ := fun x => u x - c
  have hv : ∀ x, v (x + (M:ℕ)) = v x := fun x => by simp only [v]; rw [hper]
  let a : ℤ → ℂ := fun x => if (ℓ:ℤ) ∣ x then v x - v (x + 1) else 0
  let f : ℤ → ℂ := fun x => s * z / 2 * a x
  have hLv : ∀ x, z ^ 2 * v x + 2 * (2 * v x + v (x + 1) + v (x - 1)) = - z * a x := by
    intro x
    have h0 := h x
    have hcc : c * (z ^ 2 + 8) = C := div_mul_cancel₀ _ h8
    simp only [v, a]
    split_ifs at h0 ⊢
    · linear_combination h0 - hcc
    · linear_combination h0 - hcc
  let g : ℤ → ℂ := fun x => v x - s * v (x - 1)
  let k : ℤ → ℂ := fun x => v x - s * v (x + 1)
  have hg : ∀ x, g x = f x + s * g (x + 1) := by
    intro x
    simp only [g, f, add_sub_cancel_right]
    linear_combination (-(s/2)) * hLv x + (1/2 : ℂ) * v x * hz2
  have hk : ∀ x, k x = f x + s * k (x - 1) := by
    intro x
    simp only [k, f, sub_add_cancel]
    linear_combination (-(s/2)) * hLv x + (1/2 : ℂ) * v x * hz2
  have hfa : ∀ x, a x * (1 + s) * (1 - s) = if (ℓ:ℤ) ∣ x then (1 - s) * (k x - g (x + 1)) else 0 := by
    intro x; simp only [a, k, g, add_sub_cancel_right]; split_ifs <;> ring
  have h1s' : 1 - s ≠ 0 := by
    intro h0
    have : s = 1 := by linear_combination -h0
    rw [this] at hsl; simp at hsl
  have hℓ0 : (0:ℤ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hdM : (ℓ:ℤ) ∣ (M:ℕ) := ⟨H, by simp [M]⟩
  have hf0 : ∀ x, ¬ (ℓ:ℤ) ∣ x → f x = 0 := fun x hx => by simp [f, a, hx]
  -- iterate between hubs
  have hgi : ∀ (x : ℤ), (ℓ:ℤ) ∣ x → ∀ j : ℕ, j < ℓ → g (x - j) = s ^ j * g x := by
    intro x hx j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e : x - ((j + 1 : ℕ) : ℤ) + 1 = x - j := by push_cast; ring
      rw [hg, e, ih (by omega), hf0, pow_succ]; · ring
      intro hd
      have h3 : (ℓ:ℤ) ∣ ((j + 1 : ℕ) : ℤ) := by
        have := dvd_sub hx hd; simpa using this
      have := Int.le_of_dvd (by positivity) h3
      omega
  have hki : ∀ (x : ℤ), (ℓ:ℤ) ∣ x → ∀ j : ℕ, j < ℓ → k (x + j) = s ^ j * k x := by
    intro x hx j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e : x + ((j + 1 : ℕ) : ℤ) - 1 = x + j := by push_cast; ring
      rw [hk, e, ih (by omega), hf0, pow_succ]; · ring
      intro hd
      have h3 : (ℓ:ℤ) ∣ ((j + 1 : ℕ) : ℤ) := by
        have := dvd_sub hd hx; simpa using this
      have := Int.le_of_dvd (by positivity) h3
      omega
  have hgl : ∀ x, (ℓ:ℤ) ∣ x → g (x + 1) = s ^ (ℓ - 1) * g (x + ℓ) := by
    intro x hx
    have := hgi (x + ℓ) (dvd_add hx dvd_rfl) (ℓ - 1) (by omega)
    rw [← this]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ)]; ring
  have hkl : ∀ x, (ℓ:ℤ) ∣ x → k (x - 1) = s ^ (ℓ - 1) * k (x + -(ℓ:ℤ)) := by
    intro x hx
    have := hki (x + -(ℓ:ℤ)) (dvd_add hx (by simp)) (ℓ - 1) (by omega)
    rw [← this]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ)]; ring
  have hpw : s * s ^ (ℓ - 1) = s ^ ℓ := by rw [← pow_succ']; congr 1; omega
  -- the maximum of |a|
  have haM : ∀ x, a (x + (M:ℕ)) = a x := by
    intro x
    have e : x + (M:ℕ) + 1 = (x + 1) + (M:ℕ) := by ring
    simp only [a, e, hv, (Int.dvd_add_left hdM)]
  obtain ⟨A, hA0, hA, hAm⟩ : ∃ A : ℝ, 0 ≤ A ∧ (∀ x, ‖a x‖ ≤ A) ∧ ∃ m, ‖a m‖ = A := by
    have hM' : (0:ℤ) < M := by exact_mod_cast hM
    obtain ⟨m, _, hmax⟩ := (Finset.Ico (0:ℤ) M).exists_max_image (fun x => ‖a x‖) ⟨0, by simp [hM]⟩
    have hamod : ∀ x, a (x % M) = a x := by
      intro x
      have : Function.Periodic a (M:ℤ) := haM
      have h3 := this.int_mul (x / M) (x % M)
      have e : x % M + x / M * M = x := by rw [mul_comm]; exact Int.emod_add_mul_ediv x M
      rw [← h3]; congr 1
    refine ⟨‖a m‖, norm_nonneg _, fun x => ?_, m, rfl⟩
    have := hmax (x % M) (Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩)
    rwa [hamod] at this
  -- |f| ≤ ρ |1+s| A / √2
  have hzs : ‖s * z / 2‖ = ρ * ‖1 + s‖ / Real.sqrt 2 := by
    have e : s * z / 2 = w * (I * (Real.sqrt 2 : ℝ) * (1 + s)) / 2 := by
      rw [hsdef]; linear_combination (w/2) * hw
    rw [e, norm_div, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this, div_eq_div_iff (by norm_num) hs.ne']
    linear_combination (ρ * ‖1 + s‖) * hs2
  set F := ρ * ‖1 + s‖ / Real.sqrt 2 * A with hF
  have hfF : ∀ x, ‖f x‖ ≤ F := by
    intro x; simp only [f]; rw [norm_mul, hzs]
    exact mul_le_mul_of_nonneg_left (hA x) (by positivity)
  set q := ρ ^ (2 * ℓ) with hq
  have hqn : ‖s ^ ℓ‖ = q := by rw [norm_pow, hsn, hq, pow_mul]
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hvm : ∀ x, v (x + (M:ℕ) - 1) = v (x - 1) := fun x => by
    have e : x + (M:ℕ) - 1 = (x - 1) + (M:ℕ) := by ring
    rw [e, hv]
  have hvp : ∀ x, v (x + (M:ℕ) + 1) = v (x + 1) := fun x => by
    have e : x + (M:ℕ) + 1 = (x + 1) + (M:ℕ) := by ring
    rw [e, hv]
  have hgB : ∀ x, (ℓ:ℤ) ∣ x → ‖g x‖ ≤ F / (1 - q) :=
    bd_shift hM (fun x => by simp only [g, hv, hvm]) (P := fun x => (ℓ:ℤ) ∣ x) (d := ℓ)
      (fun x hx => dvd_add hx dvd_rfl) (fun x => Int.dvd_add_left hdM) hq1 hq0 (fun x hx => by
        rw [hg, hgl x hx, ← mul_assoc, hpw]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (s ^ ℓ), hqn]; linarith [hfF x])
  have hkB : ∀ x, (ℓ:ℤ) ∣ x → ‖k x‖ ≤ F / (1 - q) :=
    bd_shift hM (fun x => by simp only [k, hv, hvp]) (P := fun x => (ℓ:ℤ) ∣ x) (d := -ℓ)
      (fun x hx => dvd_add hx (by simp)) (fun x => Int.dvd_add_left hdM) hq1 hq0 (fun x hx => by
        rw [hk, hkl x hx, ← mul_assoc, hpw]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (s ^ ℓ), hqn]; linarith [hfF x])
  -- so A = 0
  have hAz : A = 0 := by
    by_contra hne
    have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
    obtain ⟨m, hm⟩ := hAm
    have hdm : (ℓ:ℤ) ∣ m := by
      by_contra hd
      have : a m = 0 := by simp [a, hd]
      rw [this, norm_zero] at hm; exact hne hm.symm
    have e1 : a m * (1 + s) = k m - g (m + 1) := by
      have := hfa m; rw [if_pos hdm] at this
      apply mul_right_cancel₀ h1s'; linear_combination this
    set Q := ρ ^ (2 * ℓ - 1) with hQ
    have hQ0 : 0 < Q := by positivity
    have hQρ : ρ * Q = q := by rw [hQ, hq, ← pow_succ']; congr 1; omega
    have hpp : ρ * ‖s ^ (ℓ - 1)‖ = Q := by
      rw [norm_pow, hsn, ← pow_mul, hQ, ← pow_succ']; congr 1; omega
    have h3 : A * ‖1 + s‖ ≤ F / (1 - q) * (1 + ‖s ^ (ℓ - 1)‖) := by
      calc A * ‖1 + s‖ = ‖a m * (1 + s)‖ := by rw [norm_mul, hm]
        _ ≤ ‖k m‖ + ‖g (m + 1)‖ := by rw [e1]; exact norm_sub_le _ _
        _ ≤ F / (1 - q) + ‖s ^ (ℓ - 1)‖ * (F / (1 - q)) := by
          refine add_le_add (hkB m hdm) ?_
          rw [hgl m hdm, norm_mul]
          exact mul_le_mul_of_nonneg_left (hgB _ (dvd_add hdm dvd_rfl)) (norm_nonneg _)
        _ = _ := by ring
    have hT : 0 < A * ‖1 + s‖ := mul_pos hApos (norm_pos_iff.2 h1s)
    have h4 : Real.sqrt 2 * (1 - q) ≤ ρ + Q := by
      have e : F / (1 - q) * (1 + ‖s ^ (ℓ - 1)‖) = A * ‖1 + s‖ * ((ρ + Q) / (Real.sqrt 2 * (1 - q))) := by
        rw [hF, ← hpp]; field_simp
      rw [e] at h3
      have h5 : 1 ≤ (ρ + Q) / (Real.sqrt 2 * (1 - q)) := by
        by_contra hlt; push_neg at hlt; nlinarith
      rwa [le_div_iff₀ (mul_pos hs (by linarith)), one_mul] at h5
    have hQ6 : 6 * Q ≤ 1 := by
      have : (ρ * β) ^ (2 * ℓ - 1) ≤ 1 := pow_le_one₀ (by positivity) hsm
      rw [mul_pow] at this
      nlinarith
    have h14 : (1.414:ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hqQ : q ≤ Q := by rw [← hQρ]; nlinarith
    nlinarith
  -- then everything vanishes
  have hf : ∀ x, f x = 0 := fun x => by
    have := hfF x; rw [hF, hAz, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hkz : ∀ x, k x = 0 := fun x => by
    have := bd_shift hM (X := k) (fun x => by simp only [k, hv, hvp]) (P := fun _ => True) (d := -1)
      (fun _ _ => trivial) (fun _ => Iff.rfl) (F := 0) hsl (norm_nonneg s) (fun x _ => by
        rw [hk, hf, zero_add, norm_mul, zero_add]; exact le_of_eq (by rfl)) x trivial
    simpa using this
  intro x
  have hvz : v x = 0 := by
    have := bd_shift hM (X := v) hv (P := fun _ => True) (d := 1)
      (fun _ _ => trivial) (fun _ => Iff.rfl) (F := 0) hsl (norm_nonneg s) (fun x _ => by
        have h3 : v x = s * v (x + 1) := by have := hkz x; simp only [k] at this; linear_combination this
        rw [zero_add, ← norm_mul, ← h3]) x trivial
    simpa using this
  simp only [v] at hvz
  linear_combination hvz

end CTLN.Ring
