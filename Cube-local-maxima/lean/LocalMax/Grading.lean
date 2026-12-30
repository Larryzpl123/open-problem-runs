import LocalMax.AdaptedBasis

/-!
# Average sensitivity of polynomial threshold functions

A formalisation of the inequality `I(sgn p) ≤ 8 d √n` (OpenAI, *Average sensitivity of polynomial
threshold functions*, 25 September 2026). The argument follows that paper, with real signs in
place of the complex unitary used there.
-/

open Finset BigOperators Matrix

namespace LocalMax

variable {n : ℕ}

/-- Squared Hilbert–Schmidt norm. -/
def hs (A : Matrix (V n) (V n) ℝ) : ℝ := ∑ x, ∑ y, A x y ^ 2

lemma hs_eq_trace (A : Matrix (V n) (V n) ℝ) : hs A = (A * Aᵀ).trace := by
  simp [hs, Matrix.trace, Matrix.mul_apply, sq]

lemma hs_conj {B : Matrix (V n) (V n) ℝ} (h1 : B * Bᵀ = 1) (A : Matrix (V n) (V n) ℝ) :
    hs (Bᵀ * A * B) = hs A := by
  rw [hs_eq_trace, hs_eq_trace]
  have : Bᵀ * A * B * (Bᵀ * A * B)ᵀ = Bᵀ * (A * Aᵀ * B) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B Bᵀ, h1, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- Centered grade. -/
noncomputable def cg (S : V n) : ℝ := (wt S : ℝ) - n / 2

lemma cg_eq (S : V n) : cg S = (∑ i, sg (S i)) / 2 := by
  have h : ∑ i, sg (S i) = 2 * (wt S : ℝ) - n := by
    have : ∀ i, sg (S i) = 2 * (if S i = true then (1:ℝ) else 0) - 1 := by
      intro i; cases S i <;> simp [sg]; norm_num
    simp_rw [this]
    rw [sum_sub_distrib, ← mul_sum]; simp [wt]
  rw [h, cg]; ring

lemma card_V : ∑ _x : V n, (1:ℝ) = 2 ^ n := by simp

lemma sum_sg_mul (i j : Fin n) : ∑ S : V n, sg (S i) * sg (S j) = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h; simp [sg_mul_self]
  · have e : ∑ S : V n, sg (S i) * sg (S j) = - ∑ S : V n, sg (S i) * sg (S j) := by
      conv_lhs => rw [← sum_flip i]
      rw [← sum_neg_distrib]; refine sum_congr rfl fun S _ => ?_
      simp [flip, sg_not, Ne.symm h]
    linarith

lemma sum_cg_sq : ∑ S : V n, cg S ^ 2 = n * 2 ^ n / 4 := by
  have : ∀ S : V n, cg S ^ 2 = (∑ i, ∑ j, sg (S i) * sg (S j)) / 4 := by
    intro S; rw [cg_eq, div_pow, sq, sum_mul_sum]; norm_num
  simp_rw [this]; rw [← sum_div, sum_comm]
  congr 1
  have h2 : ∀ i : Fin n, ∑ S : V n, ∑ j, sg (S i) * sg (S j) = 2 ^ n := by
    intro i; rw [sum_comm]; simp [sum_sg_mul]
  simp_rw [h2]; simp

/-- Complement. -/
def compl (S : V n) : V n := fun i => !(S i)
lemma cg_compl (S : V n) : cg (compl S) = - cg S := by
  rw [cg_eq, cg_eq]; simp [compl, sg_not, neg_div]
lemma compl_compl' (S : V n) : compl (compl S) = S := by funext i; simp [compl]

lemma sum_odd (g : ℝ → ℝ) (hg : ∀ t, g (-t) = - g t) : ∑ S : V n, g (cg S) = 0 := by
  have e : ∑ S : V n, g (cg S) = ∑ S : V n, g (cg (compl S)) :=
    ((⟨compl, compl, compl_compl', compl_compl'⟩ : V n ≃ V n).sum_comp (fun S => g (cg S))).symm
  simp_rw [cg_compl, hg] at e
  rw [sum_neg_distrib] at e; linarith

lemma sum_abs_cg : ∑ S : V n, |cg S| ≤ √n * 2 ^ n / 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun S : V n => |cg S|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sq_abs, sum_cg_sq, card_V] at h
  have h2 : (√n * 2 ^ n / 2) ^ 2 = (n * 2 ^ n / 4) * (2:ℝ) ^ n := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  rw [← h2] at h
  exact abs_le_of_sq_le_sq' h (by positivity) |>.2

/-- Sign patterns used to write `s - t` for adjacent grades. -/
def ep (s : ℕ) : ℝ := (-1) ^ s
def si (s : ℕ) : ℝ := (-1) ^ (s / 2)

lemma ep_sq (s : ℕ) : ep s ^ 2 = 1 := by unfold ep; rw [← pow_mul, mul_comm, pow_mul]; norm_num
lemma si_sq (s : ℕ) : si s ^ 2 = 1 := by unfold si; rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma ep_si_succ (s : ℕ) : -ep s * si s * ((1 - ep s * ep (s+1)) / 2) * si (s+1) = -1 ∧
    -ep (s+1) * si (s+1) * ((1 - ep (s+1) * ep s) / 2) * si s = 1 := by
  have h1 : ep (s+1) = - ep s := by simp [ep, pow_succ]
  have h2 := ep_sq s
  have h3 : ep s * si s * si (s+1) = 1 := by
    unfold ep si
    rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
    · rw [show 2*m/2 = m by omega, show (2*m+1)/2 = m by omega, ← pow_add, ← pow_add]
      exact Even.neg_one_pow ⟨2*m, by ring⟩
    · rw [show (2*m+1)/2 = m by omega, show (2*m+1+1)/2 = m+1 by omega, ← pow_add, ← pow_add]
      exact Even.neg_one_pow ⟨2*m+1, by ring⟩
  rw [h1]
  constructor
  · linear_combination (-(1 + ep s ^ 2)/2) * h3 - h2 / 2
  · linear_combination ((1 + ep s ^ 2)/2) * h3 + h2 / 2

lemma adj_sign (s t : ℕ) (h : s ≤ t + 1) (h' : t ≤ s + 1) :
    (s:ℝ) - t = -ep s * si s * ((1 - ep s * ep t) / 2) * si t := by
  rcases Nat.lt_trichotomy s t with a | a | a
  · obtain rfl : t = s + 1 := by omega
    rw [(ep_si_succ s).1]; push_cast; ring
  · subst a
    have := ep_sq s
    have : ep s * ep s = 1 := by rw [← sq]; exact this
    rw [this]; ring
  · obtain rfl : s = t + 1 := by omega
    rw [(ep_si_succ t).2]; push_cast; ring

/-- Hamming distance. -/
def dist' (x y : V n) : ℕ := (univ.filter fun i => x i ≠ y i).card

lemma sum_sg_sub (x y : V n) : ∑ i, (sg (y i) - sg (x i)) ^ 2 = 4 * (dist' x y : ℝ) := by
  have : ∀ i, (sg (y i) - sg (x i)) ^ 2 = 4 * (if x i ≠ y i then (1:ℝ) else 0) := by
    intro i; cases x i <;> cases y i <;> simp [sg] <;> norm_num
  simp_rw [this]; rw [← mul_sum]; simp [dist', Finset.card_filter]

section core

variable (B : Matrix (V n) (V n) ℝ) (h1 : B * Bᵀ = 1) (h2 : Bᵀ * B = 1)

/-- Multiplication by a function. -/
abbrev mult (f : V n → ℝ) : Matrix (V n) (V n) ℝ := Matrix.diagonal f

/-- The centered grading operator, in the point basis. -/
noncomputable def Mop : Matrix (V n) (V n) ℝ := Bᵀ * Matrix.diagonal cg * B

/-- A function's multiplication operator in the basis `B`. -/
def tw (f : V n → ℝ) : Matrix (V n) (V n) ℝ := B * mult f * Bᵀ

include h1 in
lemma hs_M : hs (Mop B) = n * 2 ^ n / 4 := by
  rw [Mop, hs_conj h1, ← sum_cg_sq]
  unfold hs; refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · simp
  · intro y _ hy; simp [Matrix.diagonal_apply_ne _ hy.symm]
  · simp

include h2 in
lemma mult_eq (f : V n → ℝ) : mult f = Bᵀ * tw B f * B := by
  unfold tw
  calc mult f = (Bᵀ * B) * mult f * (Bᵀ * B) := by rw [h2]; simp
    _ = _ := by simp only [Matrix.mul_assoc]

include h2 in
lemma comm_eq (f : V n → ℝ) : Mop B * mult f - mult f * Mop B
    = Bᵀ * (Matrix.diagonal cg * tw B f - tw B f * Matrix.diagonal cg) * B := by
  unfold Mop tw
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one]
  · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Bᵀ B, h2, Matrix.one_mul]

include h2 in
lemma anti_eq (f : V n → ℝ) : Mop B * mult f + mult f * Mop B
    = Bᵀ * (Matrix.diagonal cg * tw B f + tw B f * Matrix.diagonal cg) * B := by
  unfold Mop tw
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one]
  · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Bᵀ B, h2, Matrix.one_mul]

lemma tw_apply (f : V n → ℝ) (S T : V n) : tw B f S T = ∑ x, B S x * f x * B T x := by
  unfold tw mult; rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal]

include h1 h2 in
lemma tw_row (f : V n → ℝ) (hf : ∀ x, f x * f x = 1) (S : V n) : ∑ T, tw B f S T ^ 2 = 1 := by
  have : tw B f * (tw B f)ᵀ = 1 := by
    unfold tw
    calc B * mult f * Bᵀ * (B * mult f * Bᵀ)ᵀ
        = B * mult f * (Bᵀ * B) * mult f * Bᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = B * (mult f * mult f) * Bᵀ := by rw [h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]; simp_rw [hf]
          rw [Matrix.diagonal_one, Matrix.mul_one, h1]
  have h := congrFun (congrFun this S) S
  simpa [Matrix.mul_apply, sq] using h

lemma tw_symm (f : V n → ℝ) (S T : V n) : tw B f S T = tw B f T S := by
  rw [tw_apply, tw_apply]; exact sum_congr rfl fun x _ => by ring

include h1 in
lemma parseval (u : V n → ℝ) : ∑ z, (∑ S, u S * B S z) ^ 2 = ∑ S, u S ^ 2 := by
  calc ∑ z, (∑ S, u S * B S z) ^ 2 = (u ᵥ* B) ⬝ᵥ (u ᵥ* B) :=
        sum_congr rfl fun z _ => by rw [sq]; rfl
    _ = u ⬝ᵥ u := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, h1]; simp
    _ = ∑ S, u S ^ 2 := sum_congr rfl fun S _ => by rw [sq]

include h1 in
/-- Multiplication by a sign is a contraction. -/
lemma bil (f : V n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (u v : V n → ℝ) :
    |∑ S, ∑ T, u S * tw B f S T * v T| ≤ (∑ S, u S ^ 2 + ∑ S, v S ^ 2) / 2 := by
  have e : ∑ S, ∑ T, u S * tw B f S T * v T
      = ∑ z, f z * (∑ S, u S * B S z) * (∑ T, v T * B T z) := by
    have l : ∀ S T, u S * tw B f S T * v T = ∑ z, u S * (B S z * f z * B T z) * v T := by
      intro S T; rw [tw_apply, mul_sum, sum_mul]
    have r : ∀ z, f z * (∑ S, u S * B S z) * (∑ T, v T * B T z)
        = ∑ S, ∑ T, u S * (B S z * f z * B T z) * v T := by
      intro z; rw [mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun T _ => by ring
    simp_rw [l, r]
    calc _ = ∑ S, ∑ z, ∑ T, u S * (B S z * f z * B T z) * v T :=
          sum_congr rfl fun S _ => sum_comm
      _ = _ := sum_comm
  rw [e, ← parseval B h1 u, ← parseval B h1 v, ← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  generalize (∑ S, u S * B S z) = a
  generalize (∑ S, v S * B S z) = b
  rcases hf z with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

end core

end LocalMax
