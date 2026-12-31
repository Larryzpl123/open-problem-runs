import LocalMax.Grading

open Finset BigOperators Matrix

namespace LocalMax

variable {n : ℕ}

section core
variable (B : Matrix (V n) (V n) ℝ) (h1 : B * Bᵀ = 1) (h2 : Bᵀ * B = 1)

lemma conj_apply (A : Matrix (V n) (V n) ℝ) (x y : V n) :
    (Bᵀ * A * B) x y = ∑ S, ∑ T, B S x * A S T * B T y := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, sum_mul, Matrix.transpose_apply]
  exact sum_comm

include h2 in
lemma col_sq (x : V n) : ∑ S, B S x ^ 2 = 1 := by
  have h := congrFun (congrFun h2 x) x
  simpa [Matrix.mul_apply, sq] using h

/-- Multiplication by a coordinate only connects equal or adjacent grades. -/
def Local : Prop := ∀ (i : Fin n) (S T : V n), wt T + 1 < wt S → tw B (fun x => sg (x i)) S T = 0

lemma local_diff (hl : Local B) (i : Fin n) (S T : V n) :
    (cg S - cg T) * tw B (fun x => sg (x i)) S T
      = (-ep (wt S) * si (wt S) * ((1 - ep (wt S) * ep (wt T)) / 2) * si (wt T))
        * tw B (fun x => sg (x i)) S T := by
  by_cases h : wt T + 1 < wt S
  · rw [hl i S T h]; ring
  · by_cases h' : wt S + 1 < wt T
    · rw [tw_symm, hl i T S h']; ring
    · rw [← adj_sign _ _ (by omega) (by omega)]; unfold cg; ring

lemma comm_apply (f : V n → ℝ) (x y : V n) :
    (Mop B * mult f - mult f * Mop B) x y = Mop B x y * (f y - f x) := by
  simp [mult, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

lemma diag_comm_apply (A : Matrix (V n) (V n) ℝ) (S T : V n) :
    (Matrix.diagonal cg * A - A * Matrix.diagonal cg : Matrix (V n) (V n) ℝ) S T = (cg S - cg T) * A S T := by
  simp [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

lemma diag_anti_apply (A : Matrix (V n) (V n) ℝ) (S T : V n) :
    (Matrix.diagonal cg * A + A * Matrix.diagonal cg : Matrix (V n) (V n) ℝ) S T = (cg S + cg T) * A S T := by
  simp [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

lemma sq_mul_si (s : ℕ) (r : ℝ) : (si s * r) ^ 2 = r ^ 2 := by rw [mul_pow, si_sq, one_mul]
lemma sq_mul_ep (s : ℕ) (r : ℝ) : (ep s * r) ^ 2 = r ^ 2 := by rw [mul_pow, ep_sq, one_mul]

include h1 h2 in
lemma entry_bound (hl : Local B) (x y : V n) (hxy : x ≠ y) : Mop B x y ^ 2 ≤ 1 / 4 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  have hz := comm_apply B (fun x => sg (x i)) x y
  rw [comm_eq B h2, conj_apply] at hz
  simp_rw [diag_comm_apply, local_diff B hl] at hz
  let u : V n → ℝ := fun S => si (wt S) * (ep (wt S) * B S x)
  let v : V n → ℝ := fun T => si (wt T) * B T y
  let u' : V n → ℝ := fun S => si (wt S) * B S x
  let v' : V n → ℝ := fun T => si (wt T) * (ep (wt T) * B T y)
  have hf : ∀ x : V n, sg (x i) = 1 ∨ sg (x i) = -1 := fun x => sg_cases _
  have b1 := bil B h1 (fun x => sg (x i)) hf u v
  have b2 := bil B h1 (fun x => sg (x i)) hf u' v'
  simp only [u, v, u', v', sq_mul_si, sq_mul_ep, col_sq B h2] at b1 b2
  have e : ∑ S, ∑ T, B S x * ((-ep (wt S) * si (wt S) * ((1 - ep (wt S) * ep (wt T)) / 2) * si (wt T))
        * tw B (fun x => sg (x i)) S T) * B T y
      = (-(∑ S, ∑ T, si (wt S) * (ep (wt S) * B S x) * tw B (fun x => sg (x i)) S T * (si (wt T) * B T y))
        + ∑ S, ∑ T, si (wt S) * B S x * tw B (fun x => sg (x i)) S T * (si (wt T) * (ep (wt T) * B T y))) / 2 := by
    rw [← sum_neg_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_neg_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun T _ => ?_
    have := ep_sq (wt S)
    linear_combination (B S x * si (wt S) * si (wt T) * ep (wt T) * tw B (fun x => sg (x i)) S T * B T y / 2) * this
  rw [e] at hz
  rw [abs_le] at b1 b2
  have hd : (sg (y i) - sg (x i)) ^ 2 = 4 := by
    revert hi; cases x i <;> cases y i <;> simp [sg] <;> norm_num
  have h4 : (Mop B x y * (sg (y i) - sg (x i))) ^ 2 ≤ 1 := by
    rw [← hz, sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  rw [mul_pow, hd] at h4; linarith

include h1 h2 in
/-- `∑ ρ(x,y) M(x,y)² ≤ ∑ M(x,y)²`. -/
lemma far_bound (hl : Local B) :
    ∑ x, ∑ y, (dist' x y : ℝ) * Mop B x y ^ 2 ≤ hs (Mop B) := by
  have hi : ∀ i : Fin n, ∑ x, ∑ y, (Mop B x y * (sg (y i) - sg (x i))) ^ 2 ≤ 2 ^ n := by
    intro i
    have e : ∑ x, ∑ y, (Mop B x y * (sg (y i) - sg (x i))) ^ 2
        = hs (Mop B * mult (fun x => sg (x i)) - mult (fun x => sg (x i)) * Mop B) := by
      unfold hs; simp_rw [comm_apply]
    rw [e, comm_eq B h2, hs_conj h1]
    have hrow : ∀ S : V n, ∑ T, tw B (fun x => sg (x i)) S T ^ 2 = 1 :=
      tw_row B h1 h2 _ fun x => sg_mul_self _
    calc _ ≤ ∑ S : V n, ∑ T, tw B (fun x => sg (x i)) S T ^ 2 := by
          unfold hs; refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
          rw [diag_comm_apply]
          by_cases h : wt T + 1 < wt S
          · rw [hl i S T h]; simp
          · by_cases h' : wt S + 1 < wt T
            · rw [tw_symm, hl i T S h']; simp
            · rw [mul_pow]
              have : (cg S - cg T) ^ 2 ≤ 1 := by
                have a : (wt S : ℝ) ≤ wt T + 1 := by exact_mod_cast not_lt.1 h
                have b : (wt T : ℝ) ≤ wt S + 1 := by exact_mod_cast not_lt.1 h'
                rw [sq_le_one_iff_abs_le_one, abs_le]; unfold cg; constructor <;> linarith
              nlinarith [sq_nonneg (tw B (fun x => sg (x i)) S T)]
      _ = 2 ^ n := by simp_rw [hrow]; exact card_V
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hi i
  have e2 : ∑ i : Fin n, ∑ x, ∑ y, (Mop B x y * (sg (y i) - sg (x i))) ^ 2
      = 4 * ∑ x, ∑ y, (dist' x y : ℝ) * Mop B x y ^ 2 := by
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun y _ => ?_
    simp_rw [mul_pow]; rw [← mul_sum, sum_sg_sub]; ring
  rw [e2] at hsum
  rw [hs_M B h1]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

lemma dist_eq_zero {x y : V n} : dist' x y = 0 ↔ x = y := by
  simp [dist', funext_iff, filter_eq_empty_iff]

lemma dist_eq_one {x y : V n} : dist' x y = 1 ↔ ∃ i, y = flip i x := by
  unfold dist'; rw [card_eq_one]
  constructor
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
    funext j
    have hj := Finset.ext_iff.1 hi j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hj
    by_cases e : j = i
    · subst e; have := hj.2 rfl; simp only [flip, Function.update_self]
      revert this; cases x j <;> cases y j <;> simp
    · have := (not_congr hj).2 e; push Not at this; simp [flip, e, this]
  · rintro ⟨i, rfl⟩; refine ⟨i, ?_⟩
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases e : j = i
    · subst e; simp [flip]
    · simp [flip, e]

lemma sum_neighbors (F : V n → V n → ℝ) :
    ∑ x, ∑ y, (if dist' x y = 1 then F x y else 0) = ∑ i, ∑ x, F x (flip i x) := by
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => flip i x) ?_ ?_ ?_ ?_
  · intro i _; simp only [mem_filter, mem_univ, true_and]; exact dist_eq_one.2 ⟨i, rfl⟩
  · intro i _ j _ h
    by_contra hij
    have := congrFun h i
    simp [flip, hij] at this
  · intro y hy; obtain ⟨i, rfl⟩ := dist_eq_one.1 (mem_filter.1 hy).2; exact ⟨i, mem_univ _, rfl⟩
  · intro i _; rfl

include h1 h2 in
/-- Recovering equal-sign edges from the anticommutator. -/
lemma edges_le (hl : Local B) (h : V n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    ∑ i, ∑ x, (if h x = h (flip i x) then (1:ℝ) else 0)
      ≤ 2 * hs (Mop B * mult h + mult h * Mop B) := by
  rw [← sum_neighbors (fun x y => if h x = h y then (1:ℝ) else 0)]
  have hT : ∀ x y, (Mop B * mult h + mult h * Mop B) x y = Mop B x y * (h x + h y) := by
    intro x y; simp [mult, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have pt : ∀ x y, (if dist' x y = 1 then (if h x = h y then (1:ℝ) else 0) else 0)
      ≤ 2 * (Mop B * mult h + mult h * Mop B) x y ^ 2
        + ((if dist' x y = 1 then (1:ℝ) else 0) - 4 * Mop B x y ^ 2)
        + 4 * ((dist' x y : ℝ) * Mop B x y ^ 2 - Mop B x y ^ 2) := by
    intro x y
    rw [hT]
    have m0 := sq_nonneg (Mop B x y)
    rcases Nat.lt_trichotomy (dist' x y) 1 with a | a | a
    · have a0 : dist' x y = 0 := by omega
      have := dist_eq_zero.1 a0; subst this
      simp only [a0]
      rcases hh x with b | b <;> rw [b] <;> norm_num <;> nlinarith
    · have hne : x ≠ y := by intro e; rw [dist_eq_zero.2 e] at a; omega
      have eb := entry_bound B h1 h2 hl x y hne
      simp only [a]
      rcases hh x with b | b <;> rcases hh y with c | c <;> rw [b, c] <;> norm_num <;> nlinarith
    · have : (2:ℝ) ≤ dist' x y := by exact_mod_cast a
      have hn : dist' x y ≠ 1 := by omega
      simp only [hn, ite_false]
      nlinarith [sq_nonneg (Mop B x y * (h x + h y))]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => pt x y).trans ?_
  have hc : ∑ x : V n, ∑ y, (if dist' x y = 1 then (1:ℝ) else 0) = n * 2 ^ n := by
    rw [sum_neighbors (fun _ _ => (1:ℝ))]; simp
  have hM := hs_M B h1
  have hF := far_bound B h1 h2 hl
  unfold hs at hM hF ⊢
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hc]; linarith

include h1 h2 in
/-- The coupling estimate. -/
lemma anti_bound (d : ℕ) (h : V n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hz : ∀ S T : V n, wt S + wt T + d < n → tw B h S T = 0) :
    hs (Mop B * mult h + mult h * Mop B) ≤ 4 * d * √n * 2 ^ n := by
  rw [anti_eq B h2, hs_conj h1]
  have hsq : ∀ x, h x * h x = 1 := by intro x; rcases hh x with a | a <;> rw [a] <;> norm_num
  have hrow := tw_row B h1 h2 h hsq
  have hcol : ∀ T, ∑ S, tw B h S T ^ 2 = 1 := by
    intro T; rw [← hrow T]; exact sum_congr rfl fun S _ => by rw [tw_symm]
  let g : ℝ → ℝ := fun t => t * |t| / 2
  have hg : ∀ t, g (-t) = - g t := by intro t; simp only [g, abs_neg]; ring
  have pt : ∀ S T : V n, ((Matrix.diagonal cg * tw B h + tw B h * Matrix.diagonal cg : Matrix (V n) (V n) ℝ) S T) ^ 2
      ≤ 4 * (d * (|cg S| + |cg T|) + (g (cg T) + g (cg S))) * tw B h S T ^ 2 := by
    intro S T
    rw [diag_anti_apply, mul_pow]
    by_cases hc : wt S + wt T + d < n
    · rw [hz S T hc]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hd : -(cg S + cg T) ≤ d := by
        have : (n:ℝ) ≤ wt S + wt T + d := by exact_mod_cast not_lt.1 hc
        unfold cg; linarith
      have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
      generalize cg S = a at *
      generalize cg T = b at *
      simp only [g]
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith [mul_nonneg d0 ha, mul_nonneg d0 hb, sq_nonneg (a - b)]
      · rw [abs_of_nonneg ha, abs_of_nonpos hb]
        rcases le_total 0 (a + b) with hs | hs
        · nlinarith [mul_nonneg d0 ha, mul_nonneg d0 (neg_nonneg.2 hb), mul_nonneg hs (neg_nonneg.2 hb)]
        · nlinarith [mul_nonneg (sub_nonneg.2 hd) ha, mul_nonneg (sub_nonneg.2 hd) (neg_nonneg.2 hb),
            mul_nonneg (neg_nonneg.2 hs) ha, mul_nonneg (neg_nonneg.2 hs) (neg_nonneg.2 hb)]
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]
        rcases le_total 0 (a + b) with hs | hs
        · nlinarith [mul_nonneg d0 hb, mul_nonneg d0 (neg_nonneg.2 ha), mul_nonneg hs (neg_nonneg.2 ha)]
        · nlinarith [mul_nonneg (sub_nonneg.2 hd) hb, mul_nonneg (sub_nonneg.2 hd) (neg_nonneg.2 ha),
            mul_nonneg (neg_nonneg.2 hs) hb, mul_nonneg (neg_nonneg.2 hs) (neg_nonneg.2 ha)]
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]
        nlinarith [mul_nonneg (sub_nonneg.2 hd) (neg_nonneg.2 ha), mul_nonneg (sub_nonneg.2 hd) (neg_nonneg.2 hb),
          mul_nonneg (neg_nonneg.2 ha) (neg_nonneg.2 hb)]
  unfold hs
  refine (sum_le_sum fun S _ => sum_le_sum fun T _ => pt S T).trans ?_
  have split : ∑ S : V n, ∑ T, 4 * (d * (|cg S| + |cg T|) + (g (cg T) + g (cg S))) * tw B h S T ^ 2
      = ∑ S : V n, 4 * (d * |cg S| + g (cg S)) * ∑ T, tw B h S T ^ 2
        + ∑ T : V n, 4 * (d * |cg T| + g (cg T)) * ∑ S, tw B h S T ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset (V n))) (t := univ)
      (f := fun T S => 4 * (d * |cg T| + g (cg T)) * tw B h S T ^ 2), ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun T _ => by ring
  rw [split]
  simp_rw [hrow, hcol, mul_one, ← mul_sum, sum_add_distrib, ← mul_sum]
  rw [sum_odd g hg]
  have := mul_le_mul_of_nonneg_left (sum_abs_cg (n := n)) (Nat.cast_nonneg (α := ℝ) d)
  linarith

end core

/-- The sign with `sgn 0 = 1`. -/
noncomputable def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1
lemma sgn_cases (t : ℝ) : sgn t = 1 ∨ sgn t = -1 := by unfold sgn; split_ifs <;> simp
lemma sgn_mul_abs (t : ℝ) : sgn t * |t| = t := by
  unfold sgn; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem gl_nonzero (d : ℕ) (p : V n → ℝ) (hp : p ∈ Deg n d) (h0 : ∀ x, p x ≠ 0) :
    sens (fun x => sgn (p x)) ≤ 8 * d * √n * 2 ^ n := by
  obtain ⟨b, bo, bd, bz⟩ := exists_adapted (fun x => |p x|) (fun x => abs_pos.2 (h0 x))
  let B : Matrix (V n) (V n) ℝ := Matrix.of b
  have h1 : B * Bᵀ = 1 := by
    ext S T; rw [Matrix.mul_apply, Matrix.one_apply, ← bo S T]; rfl
  have h2 : Bᵀ * B = 1 := mul_eq_one_comm.1 h1
  have hl : Local B := by
    intro i S T hST
    obtain ⟨a, ha, he⟩ := bd T
    rw [tw_apply, ← bz S (1 + wt T) (fun x => sg (x i) * a x) (by omega) (Deg_mul (coord_mem i) ha)]
    refine sum_congr rfl fun x _ => ?_
    change b S x * _ * b T x = _
    rw [he]; ring
  let h : V n → ℝ := fun x => chi (full n) x * sgn (p x)
  have hh : ∀ x, h x = 1 ∨ h x = -1 := by
    intro x; simp only [h]
    rcases chi_cases (full n) x with a | a <;> rcases sgn_cases (p x) with c | c <;> rw [a, c] <;> norm_num
  have hz : ∀ S T : V n, wt S + wt T + d < n → tw B h S T = 0 := by
    intro S T hST
    obtain ⟨a, ha, he⟩ := bd S
    obtain ⟨a', ha', he'⟩ := bd T
    rw [tw_apply, ← full_orth hST (Deg_mul (Deg_mul ha ha') hp)]
    refine sum_congr rfl fun x _ => ?_
    change b S x * _ * b T x = _
    rw [he, he']
    have q : √|p x| * √|p x| = |p x| := Real.mul_self_sqrt (abs_nonneg _)
    calc √|p x| * a x * (chi (full n) x * sgn (p x)) * (√|p x| * a' x)
        = chi (full n) x * (a x * a' x * (sgn (p x) * (√|p x| * √|p x|))) := by ring
      _ = _ := by rw [q, sgn_mul_abs]
  have e := edges_le B h1 h2 hl h hh
  have a := anti_bound B h1 h2 d h hh hz
  have s : sens (fun x => sgn (p x)) = ∑ i, ∑ x, (if h x = h (flip i x) then (1:ℝ) else 0) := by
    unfold sens; refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    have hc : chi (full n) (flip i x) = - chi (full n) x := chi_flip _ _ _ rfl
    simp only [h, hc]
    rcases chi_cases (full n) x with u | u <;> rcases sgn_cases (p x) with c | c <;>
      rcases sgn_cases (p (flip i x)) with c' | c' <;> simp only [u, c, c'] <;> norm_num
  rw [s]; linarith

/-- **Gotsman–Linial, asymptotic form.** `I(sgn p) ≤ 8 d √n` for `deg p ≤ d`, with `sgn 0 = 1`. -/
theorem gotsman_linial (d : ℕ) (p : V n → ℝ) (hp : p ∈ Deg n d) :
    sens (fun x => sgn (p x)) ≤ 8 * d * √n * 2 ^ n := by
  obtain ⟨ε, he, hlt⟩ : ∃ ε > 0, ∀ x, p x < 0 → p x + ε < 0 := by
    let s := (univ.filter fun x => p x < 0)
    rcases s.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hx' : x ∈ s := mem_filter.2 ⟨mem_univ x, hx⟩
      rw [h] at hx'; exact absurd hx' (Finset.notMem_empty x)
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image p h
      have hm0 : p m < 0 := (mem_filter.1 hm).2
      refine ⟨-(p m) / 2, by linarith, fun x hx => ?_⟩
      have := hmax x (mem_filter.2 ⟨mem_univ x, hx⟩); linarith
  have hsgn : (fun x => sgn (p x)) = fun x => sgn (p x + ε) := by
    funext x; unfold sgn
    by_cases h : 0 ≤ p x
    · rw [ite_eq_left h, ite_eq_left (by linarith)]
    · rw [ite_eq_right h, ite_eq_right (not_le.2 (hlt x (not_le.1 h)))]
  rw [hsgn]
  refine gl_nonzero d (fun x => p x + ε) ((Deg n d).add_mem hp (const_mem ε d)) fun x => ?_
  by_cases h : 0 ≤ p x
  · linarith
  · exact (hlt x (not_le.1 h)).ne

end LocalMax
