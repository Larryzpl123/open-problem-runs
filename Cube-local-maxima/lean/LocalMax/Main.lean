import LocalMax.GotsmanLinial

/-!
# Strict local extrema of polynomials on the cube, and fixed points of Boolean networks
-/

open Finset BigOperators

namespace LocalMax

variable {n : ℕ}

/-- `x` with coordinate `i` set to `b`. -/
def put (i : Fin n) (b : Bool) (x : V n) : V n := Function.update x i b

lemma put_flip (i : Fin n) (b : Bool) (x : V n) : put i b (flip i x) = put i b x := by
  unfold put flip; rw [Function.update_idem]
lemma put_self (i : Fin n) (x : V n) : put i (x i) x = x := by simp [put]
lemma put_not (i : Fin n) (x : V n) : put i (!x i) x = flip i x := rfl

/-- `f(x_i = 1) - f(x_i = 0)`. -/
def der (i : Fin n) (f : V n → ℝ) : V n → ℝ := fun x => f (put i true x) - f (put i false x)

lemma der_flip (i : Fin n) (f : V n → ℝ) (x : V n) : der i f (flip i x) = der i f x := by
  simp [der, put_flip]

lemma sg_mul_der (i : Fin n) (f : V n → ℝ) (x : V n) : sg (x i) * der i f x = f x - f (flip i x) := by
  have a := put_self i x
  have b := put_not i x
  unfold der
  rcases Bool.eq_false_or_eq_true (x i) with h | h <;> rw [h] at a b ⊢ <;> simp only [Bool.not_true, Bool.not_false] at b <;>
    rw [a, b] <;> simp [sg]

lemma der_chi_mem (i : Fin n) (S : V n) {k : ℕ} (h : wt S ≤ k + 1) : der i (chi S) ∈ Deg n k := by
  rcases Bool.eq_false_or_eq_true (S i) with hS | hS
  · have hw : wt (put i false S) ≤ k := by
      have : wt (put i false S) + 1 ≤ wt S := by
        unfold wt
        have e : (univ.filter fun j => S j = true) = insert i (univ.filter fun j => put i false S j = true) := by
          ext j; rw [mem_insert, mem_filter, mem_filter]
          by_cases hj : j = i
          · subst hj; simp [hS]
          · simp [put, hj]
        rw [e, card_insert_of_notMem (by rw [mem_filter]; simp [put])]
      omega
    have e : der i (chi S) = (2:ℝ) • chi (put i false S) := by
      funext x
      have t : ∀ b, chi S (put i b x) = sg b * chi (put i false S) x := by
        intro b; unfold chi
        rw [← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase univ (fun j => if put i false S j then sg (x j) else 1) (mem_univ i)]
        have : ∏ j ∈ univ.erase i, (if S j then sg (put i b x j) else 1)
            = ∏ j ∈ univ.erase i, (if put i false S j then sg (x j) else 1) :=
          prod_congr rfl fun j hj => by simp [put, ne_of_mem_erase hj]
        rw [this]; simp [put, hS]
      simp only [der, t, Pi.smul_apply, smul_eq_mul]; simp [sg]; ring
    rw [e]; exact (Deg n k).smul_mem _ (chi_mem hw)
  · have e : der i (chi S) = 0 := by
      funext x
      have a := chi_flip' S (put i false x) i hS
      have b : flip i (put i false x) = put i true x := by simp [flip, put]
      rw [b] at a; simp [der, a]
    rw [e]; exact (Deg n k).zero_mem

lemma der_mem (i : Fin n) {k : ℕ} {f : V n → ℝ} (hf : f ∈ Deg n (k + 1)) : der i f ∈ Deg n k := by
  refine Submodule.span_induction (p := fun f _ => der i f ∈ Deg n k) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩; exact der_chi_mem i S hS
  · convert (Deg n k).zero_mem using 1; funext x; simp [der]
  · intro u v _ _ hu hv; convert (Deg n k).add_mem hu hv using 1; funext x; simp [der]; ring
  · intro c u _ hu; convert (Deg n k).smul_mem c hu using 1; funext x; simp [der]; ring

/-- Multiplying a sign that does not depend on `x i` by `sg (x i)` adds `2^n` to `sens`. -/
lemma sens_mul_coord (i : Fin n) (g : V n → ℝ) (h1 : ∀ x, g x = 1 ∨ g x = -1)
    (hg : ∀ x, g (flip i x) = g x) : sens (fun x => sg (x i) * g x) = sens g + 2 ^ n := by
  unfold sens
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => ∑ x, if g x ≠ g (flip j x) then (1:ℝ) else 0) (mem_univ i)]
  have e1 : ∑ x : V n, (if sg (x i) * g x ≠ sg (flip i x i) * g (flip i x) then (1:ℝ) else 0) = 2 ^ n := by
    rw [← card_V]; refine sum_congr rfl fun x _ => ?_
    have : flip i x i = !(x i) := by simp [flip]
    rw [this, sg_not, hg, ite_eq_left]
    rcases sg_cases (x i) with a | a <;> rcases h1 x with b | b <;> rw [a, b] <;> norm_num
  have e2 : ∑ x : V n, (if g x ≠ g (flip i x) then (1:ℝ) else 0) = 0 :=
    sum_eq_zero fun x _ => by simp [hg]
  have e3 : ∑ j ∈ univ.erase i, ∑ x : V n, (if sg (x i) * g x ≠ sg (flip j x i) * g (flip j x) then (1:ℝ) else 0)
      = ∑ j ∈ univ.erase i, ∑ x, (if g x ≠ g (flip j x) then (1:ℝ) else 0) := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun x _ => ?_
    have : flip j x i = x i := by simp [flip, (ne_of_mem_erase hj).symm]
    rw [this]
    have hne : sg (x i) ≠ 0 := by rcases sg_cases (x i) with a | a <;> rw [a] <;> norm_num
    simp [hne]
  rw [e1, e2, e3]; ring

open Classical in
/-- **Theorem 1.** Let `F` be a Boolean network on `n` nodes in which node `i` does not depend on
itself. The number of `x` with `F x = x` or `F x = ¬x`, times `n²`, is at most
`∑ᵢ sens Fᵢ + n 2ⁿ`; that is, their proportion is at most `(1/n²) ∑ᵢ (I(Fᵢ) + 1)`. -/
theorem fixed_points_bound (F : V n → V n) (hF : ∀ i x, F (flip i x) i = F x i) :
    (n:ℝ) ^ 2 * (univ.filter fun x => F x = x ∨ F x = compl x).card
      ≤ ∑ i, sens (fun x => sg (F x i)) + n * 2 ^ n := by
  let h : Fin n → V n → ℝ := fun i x => sg (x i) * sg (F x i)
  have h1 : ∀ i x, h i x = 1 ∨ h i x = -1 := by
    intro i x; simp only [h]
    rcases sg_cases (x i) with a | a <;> rcases sg_cases (F x i) with b | b <;> rw [a, b] <;> norm_num
  have hodd : ∀ i x, h i (flip i x) = - h i x := by
    intro i x; simp only [h, hF]
    have : flip i x i = !(x i) := by simp [flip]
    rw [this, sg_not]; ring
  have key := card_extreme h h1 hodd
  have e : ∑ i, sens (h i) = ∑ i, sens (fun x => sg (F x i)) + n * 2 ^ n := by
    have : ∀ i, sens (h i) = sens (fun x => sg (F x i)) + 2 ^ n := fun i =>
      sens_mul_coord i (fun x => sg (F x i)) (fun x => sg_cases _) (fun x => by rw [hF])
    simp_rw [this, sum_add_distrib]; simp
  rw [← e]; refine le_trans ?_ key
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun x hx => ?_)) (sq_nonneg _)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with hx | hx
    · left; intro i; simp only [h, hx, sg_mul_self]
    · right; intro i; simp only [h, hx, compl, sg_not, mul_neg, sg_mul_self]

open Classical in
/-- **Theorem 2.** A function of degree at most `d + 1` on the `n`-cube has at most
`(8 d √n + 1) 2ⁿ / n` strict local extrema (maxima and minima together). -/
theorem extrema_bound (hn : 0 < n) (d : ℕ) (f : V n → ℝ) (hf : f ∈ Deg n (d + 1)) :
    ((univ.filter fun x => IsMaxAt f x ∨ IsMinAt f x).card : ℝ) ≤ (8 * d * √n + 1) * 2 ^ n / n := by
  let h : Fin n → V n → ℝ := fun i x => sg (x i) * sgn (der i f x)
  have h1 : ∀ i x, h i x = 1 ∨ h i x = -1 := by
    intro i x; simp only [h]
    rcases sg_cases (x i) with a | a <;> rcases sgn_cases (der i f x) with b | b <;> rw [a, b] <;> norm_num
  have hodd : ∀ i x, h i (flip i x) = - h i x := by
    intro i x; simp only [h, der_flip]
    have : flip i x i = !(x i) := by simp [flip]
    rw [this, sg_not]; ring
  have key := card_extreme h h1 hodd
  have e : ∑ i, sens (h i) ≤ n * ((8 * d * √n + 1) * 2 ^ n) := by
    have : ∀ i ∈ (univ : Finset (Fin n)), sens (h i) ≤ (8 * d * √n + 1) * 2 ^ n := by
      intro i _
      have a := sens_mul_coord i (fun x => sgn (der i f x)) (fun x => sgn_cases _) (fun x => by rw [der_flip])
      have b := gotsman_linial d (der i f) (der_mem i hf)
      simp only [h]; rw [a]; linarith
    have := sum_le_card_nsmul _ _ _ this
    simpa using this
  have sub : (univ.filter fun x => IsMaxAt f x ∨ IsMinAt f x).card
      ≤ (univ.filter fun x : V n => (∀ i, h i x = 1) ∨ (∀ i, h i x = -1)).card := by
    refine card_le_card fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with hx | hx
    · left; intro i
      have p : 0 < sg (x i) * der i f x := by rw [sg_mul_der]; linarith [hx i]
      simp only [h]; revert p; unfold sgn
      rcases sg_cases (x i) with a | a <;> rw [a] <;> split_ifs with c <;> intro p <;> linarith
    · right; intro i
      have p : sg (x i) * der i f x < 0 := by rw [sg_mul_der]; linarith [hx i]
      simp only [h]; revert p; unfold sgn
      rcases sg_cases (x i) with a | a <;> rw [a] <;> split_ifs with c <;> intro p <;> linarith
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ n0]
  have s' : ((univ.filter fun x => IsMaxAt f x ∨ IsMinAt f x).card : ℝ)
      ≤ (univ.filter fun x : V n => (∀ i, h i x = 1) ∨ (∀ i, h i x = -1)).card := by exact_mod_cast sub
  have k2 := (mul_le_mul_of_nonneg_left s' (sq_nonneg (n:ℝ))).trans (key.trans e)
  have k3 : (n:ℝ) * (((univ.filter fun x => IsMaxAt f x ∨ IsMinAt f x).card : ℝ) * n)
      ≤ n * ((8 * d * √n + 1) * 2 ^ n) := by
    calc _ = (n:ℝ) ^ 2 * ((univ.filter fun x => IsMaxAt f x ∨ IsMinAt f x).card : ℝ) := by ring
      _ ≤ _ := k2
  exact le_of_mul_le_mul_left k3 n0

/-- The point of `{0,1}ⁿ` corresponding to `x`. -/
def pt (x : V n) : Fin n → ℝ := fun i => if x i then 1 else 0

lemma pt_mem (i : Fin n) (e : ℕ) : (fun x : V n => pt x i ^ e) ∈ Deg n e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using const_mem (n := n) 1 0
  · have : (fun x : V n => pt x i ^ e) = (1/2 : ℝ) • ((fun x : V n => sg (x i)) + fun _ => (1:ℝ)) := by
      funext x; cases h : x i <;> simp [pt, sg, h, he.ne'] ; norm_num
    rw [this]
    exact Deg_mono he ((Deg n 1).smul_mem _ ((Deg n 1).add_mem (coord_mem i) (const_mem 1 1)))

lemma mvPolynomial_mem (P : MvPolynomial (Fin n) ℝ) {d : ℕ} (h : P.totalDegree ≤ d) :
    (fun x : V n => MvPolynomial.eval (pt x) P) ∈ Deg n d := by
  have : (fun x : V n => MvPolynomial.eval (pt x) P)
      = ∑ m ∈ P.support, P.coeff m • fun x : V n => ∏ i, pt x i ^ m i := by
    funext x; rw [MvPolynomial.eval_eq']; simp
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hd : ∑ i, m i ≤ d := by
    refine le_trans ?_ h
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  refine Deg_mono hd ?_
  have gen : ∀ s : Finset (Fin n), (fun x : V n => ∏ i ∈ s, pt x i ^ m i) ∈ Deg n (∑ i ∈ s, m i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using const_mem (n := n) 1 0
    | insert i s hi ih =>
      simp_rw [prod_insert hi]; rw [sum_insert hi]
      exact Deg_mul (pt_mem i (m i)) ih
  exact gen univ

open Classical in
/-- **Theorem 2 for polynomials.** Let `P` be a real polynomial of total degree at most `d + 1` in
`n ≥ 1` variables. At most `(8 d √n + 1) 2ⁿ / n` points of `{0,1}ⁿ` are strict local maxima or
strict local minima of `P` (compared with the `n` points that differ in one coordinate). -/
theorem polynomial_extrema_bound (hn : 0 < n) (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ d + 1) :
    ((univ.filter fun x : V n =>
        IsMaxAt (fun y => MvPolynomial.eval (pt y) P) x ∨
        IsMinAt (fun y => MvPolynomial.eval (pt y) P) x).card : ℝ)
      ≤ (8 * d * √n + 1) * 2 ^ n / n :=
  extrema_bound hn d _ (mvPolynomial_mem P hP)

end LocalMax
