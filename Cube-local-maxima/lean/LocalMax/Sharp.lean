import LocalMax.Theorem3

/-! # The order in Theorem 3 is attained by quadratics -/

open Finset BigOperators

namespace LocalMax

/-- Two sets of the same size `s < p` with the same power sums of orders `1..s` mod `p` coincide. -/
lemma eq_of_power_sums {ι : Type*} [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime] (v : ι → ZMod p)
    (hv : Function.Injective v) (A B : Finset ι) (hc : A.card = B.card) (hs : A.card < p)
    (h : ∀ k, 1 ≤ k → k ≤ A.card → ∑ i ∈ A, v i ^ k = ∑ i ∈ B, v i ^ k) : A = B := by
  let f : A → ZMod p := fun i => v i
  let g : A → ZMod p := fun i => v (A.equivOfCardEq hc i)
  have hps : ∀ k, 1 ≤ k → k ≤ A.card →
      MvPolynomial.aeval f (MvPolynomial.psum A (ZMod p) k) = MvPolynomial.aeval g (MvPolynomial.psum A (ZMod p) k) := by
    intro k h1 h2
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    have e1 : ∑ i : A, f i ^ k = ∑ i ∈ A, v i ^ k := by
      rw [← sum_coe_sort A (fun i => v i ^ k)]
    have e2 : ∑ i : A, g i ^ k = ∑ i ∈ B, v i ^ k := by
      rw [← sum_coe_sort B (fun i => v i ^ k)]
      exact (A.equivOfCardEq hc).sum_comp (fun i : B => v i ^ k)
    rw [e1, e2, h k h1 h2]
  have hes : ∀ k, k ≤ A.card →
      MvPolynomial.aeval f (MvPolynomial.esymm A (ZMod p) k) = MvPolynomial.aeval g (MvPolynomial.esymm A (ZMod p) k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      have hk0 : (k : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact absurd (Nat.le_of_dvd hpos h0) (by omega)
      have N := MvPolynomial.mul_esymm_eq_sum A (ZMod p) k
      have N1 := congrArg (MvPolynomial.aeval f) N
      have N2 := congrArg (MvPolynomial.aeval g) N
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at N1 N2
      refine mul_left_cancel₀ hk0 ?_
      rw [N1, N2]; congr 1
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      have := mem_antidiagonal.1 ha1
      rw [ih a.1 ha2 (by omega), hps a.2 (by omega) (by omega)]
  have hm : (univ.val.map f : Multiset (ZMod p)) = univ.val.map g := by
    have hcf : Multiset.card (univ.val.map f : Multiset (ZMod p)) = A.card := by
      rw [Multiset.card_map]; exact (card_univ (α := A)).trans (Fintype.card_coe A)
    have hcg : Multiset.card (univ.val.map g : Multiset (ZMod p)) = A.card := by
      rw [Multiset.card_map]; exact (card_univ (α := A)).trans (Fintype.card_coe A)
    have key : ((univ.val.map f).map fun a => Polynomial.X - Polynomial.C a).prod
        = ((univ.val.map g).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcf, hcg]
      refine sum_congr rfl fun k hk => ?_
      have := hes k (by have := mem_range.1 hk; omega)
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm] at this
      rw [this]
    have := congrArg Polynomial.roots key
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  refine eq_of_subset_of_card_le (fun i hi => ?_) hc.ge
  have : v i ∈ (univ.val.map g : Multiset (ZMod p)) := by
    rw [← hm]; exact Multiset.mem_map.2 ⟨⟨i, hi⟩, mem_univ (⟨i, hi⟩ : A), rfl⟩
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 this
  have := hv hj
  rw [← this]; exact (A.equivOfCardEq hc j).2

/-- Reading digits in base `D`. -/
lemma digits_eq (D : ℕ) : ∀ (r : ℕ) (a b : ℕ → ℕ), (∀ k < r, a k < D) → (∀ k < r, b k < D) →
    ∑ k ∈ range r, a k * D ^ k = ∑ k ∈ range r, b k * D ^ k → ∀ k < r, a k = b k := by
  intro r
  induction r with
  | zero => intro a b _ _ _ k hk; omega
  | succ r ih =>
    intro a b ha hb h
    rw [sum_range_succ', sum_range_succ'] at h
    have e : ∀ c : ℕ → ℕ, ∑ k ∈ range r, c (k+1) * D ^ (k+1) = D * ∑ k ∈ range r, c (k+1) * D ^ k := by
      intro c; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e, e] at h
    simp only [pow_zero, mul_one] at h
    have a0 := ha 0 (by omega)
    have b0 := hb 0 (by omega)
    have h0 : a 0 = b 0 := by
      have := congrArg (· % D) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a0, Nat.mod_eq_of_lt b0] using this
    have h1 : ∑ k ∈ range r, a (k+1) * D ^ k = ∑ k ∈ range r, b (k+1) * D ^ k := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) (by omega)
    intro k hk
    rcases k with _ | k
    · exact h0
    · exact ih (fun k => a (k+1)) (fun k => b (k+1)) (fun k hk => ha _ (by omega)) (fun k hk => hb _ (by omega)) h1 k (by omega)

/-- Weights of size `O(n^ρ)` such that two disjoint sets with at most `2ρ + 1` elements in total have
different weight sums, unless both are empty. -/
lemma exists_weights (ρ n : ℕ) : ∃ a : Fin n → ℕ,
    (∀ i, a i ≤ (2 * ρ + 2) * ((ρ + 1) * (2 * (n + ρ + 1))) ^ ρ) ∧
    ∀ A B : Finset (Fin n), Disjoint A B → A.card + B.card ≤ 2 * ρ + 1 → ∑ i ∈ A, a i = ∑ i ∈ B, a i →
      A = ∅ ∧ B = ∅ := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n + ρ + 1) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  set D := (ρ + 1) * p with hD
  let v : Fin n → ZMod p := fun i => ((i : ℕ) : ZMod p)
  have hv : Function.Injective v := by
    intro i j h
    have := congrArg ZMod.val h
    simp only [v] at this
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    exact Fin.ext this
  let dg : Fin n → ℕ → ℕ := fun i k => (v i ^ (k + 1)).val
  have hdg : ∀ i k, dg i k < p := fun i k => ZMod.val_lt _
  let b : Fin n → ℕ := fun i => ∑ k ∈ range ρ, dg i k * D ^ k
  have hDp : p ≤ D := by rw [hD]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hb : ∀ i, b i + 1 ≤ D ^ ρ := by
    intro i
    have : ∀ r, ∑ k ∈ range r, dg i k * D ^ k + 1 ≤ D ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ, pow_succ]
        have : dg i r + 1 ≤ D := le_trans (hdg i r) hDp
        have := Nat.mul_le_mul_right (D ^ r) this
        nlinarith
    exact this ρ
  refine ⟨fun i => (2 * ρ + 2) * b i + 1, fun i => ?_, fun A B hAB hc h => ?_⟩
  · have : D ^ ρ ≤ ((ρ + 1) * (2 * (n + ρ + 1))) ^ ρ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2) _
    have h3 := Nat.mul_le_mul_left (2 * ρ + 2) ((hb i).trans this)
    have : (2 * ρ + 2) * (b i + 1) = (2 * ρ + 2) * b i + (2 * ρ + 2) := by ring
    show (2 * ρ + 2) * b i + 1 ≤ _
    omega
  · simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at h
    have hcard : A.card = B.card := by
      have := congrArg (· % (2 * ρ + 2)) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (show A.card < 2 * ρ + 2 by omega),
        Nat.mod_eq_of_lt (show B.card < 2 * ρ + 2 by omega)] using this
    have hAρ : A.card ≤ ρ := by omega
    have hsum : ∑ i ∈ A, b i = ∑ i ∈ B, b i := by
      rw [hcard] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * ρ + 2) (by omega)
    have hsw : ∀ T : Finset (Fin n), ∑ i ∈ T, b i = ∑ k ∈ range ρ, (∑ i ∈ T, dg i k) * D ^ k := by
      intro T; simp only [b]; rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [sum_mul]
    have hlt : ∀ T : Finset (Fin n), T.card ≤ ρ → ∀ k, ∑ i ∈ T, dg i k < D := by
      intro T hT k
      calc ∑ i ∈ T, dg i k ≤ ∑ i ∈ T, p := sum_le_sum fun i _ => (hdg i k).le
        _ = T.card * p := by simp
        _ ≤ ρ * p := Nat.mul_le_mul_right _ hT
        _ < D := by rw [hD]; nlinarith
    rw [hsw, hsw] at hsum
    have hd := digits_eq D ρ (fun k => ∑ i ∈ A, dg i k) (fun k => ∑ i ∈ B, dg i k)
      (fun k _ => hlt A hAρ k) (fun k _ => hlt B (hcard ▸ hAρ) k) hsum
    have hAB' : A = B := by
      refine eq_of_power_sums v hv A B hcard (by omega) fun k k1 k2 => ?_
      have := congrArg (Nat.cast : ℕ → ZMod p) (hd (k - 1) (by omega))
      simp only [dg, Nat.cast_sum, ZMod.natCast_zmod_val, Nat.sub_add_cancel k1] at this
      exact this
    subst hAB'
    have := disjoint_self.1 hAB
    exact ⟨this, this⟩

/-- The signed weight `∑ aᵢ xᵢ` with `xᵢ = ±1`. -/
def lin (a : Fin n → ℕ) (x : V n) : ℤ := ∑ i, (a i : ℤ) * (if x i then 1 else -1)

lemma lin_cast (a : Fin n → ℕ) (x : V n) : ((lin a x : ℤ) : ℝ) = ∑ i, (a i : ℝ) * sg (x i) := by
  unfold lin; push_cast; refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp [sg]

lemma lin_sub (a : Fin n → ℕ) (x y : V n) : lin a x - lin a y
    = 2 * ((∑ i ∈ univ.filter (fun i => x i = true ∧ y i = false), (a i : ℤ))
      - ∑ i ∈ univ.filter (fun i => x i = false ∧ y i = true), (a i : ℤ)) := by
  unfold lin
  rw [← sum_sub_distrib, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp <;> ring

lemma sum_sg_sg (i j : Fin n) : ∑ x : V n, sg (x i) * sg (x j) = if i = j then (2:ℝ) ^ n else 0 := by
  split_ifs with h
  · subst h; simp [sg_mul_self]
  · have : ∑ x : V n, sg (x i) * sg (x j) = - ∑ x : V n, sg (x i) * sg (x j) := by
      conv_lhs => rw [← sum_flip i]
      rw [← sum_neg_distrib]; refine sum_congr rfl fun x _ => ?_
      have hji : j ≠ i := fun e => h e.symm
      simp [flip, sg_not, hji]
    linarith

lemma lin_second_moment (a : Fin n → ℕ) : ∑ x : V n, ((lin a x : ℤ) : ℝ) ^ 2 = 2 ^ n * ∑ i, (a i : ℝ) ^ 2 := by
  simp_rw [lin_cast, sq, sum_mul_sum]
  rw [sum_comm, mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have : ∀ j, ∑ x : V n, (a i : ℝ) * sg (x i) * ((a j : ℝ) * sg (x j))
      = (a i : ℝ) * a j * (if i = j then (2:ℝ) ^ n else 0) := by
    intro j; rw [← sum_sg_sg i j, mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp_rw [this]; simp; ring

open Classical in
/-- Pigeonhole: some value of `lin a` is taken at least `2ⁿ / (8 √n M)` times. -/
lemma exists_level (hn : 0 < n) (a : Fin n → ℕ) (M : ℕ) (hM : 0 < M) (ha : ∀ i, a i ≤ M) :
    ∃ w : ℤ, (2:ℝ) ^ n ≤ 8 * (√n * M) * (univ.filter fun x : V n => lin a x = w).card := by
  have hs : (1:ℝ) ≤ √n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  set R : ℝ := √n * M with hR
  have hR1 : 1 ≤ R := by nlinarith
  have hRsq : R ^ 2 = n * M ^ 2 := by rw [hR, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  set K : ℤ := ⌊2 * R⌋ with hK
  have hK1 : (K:ℝ) ≤ 2 * R := Int.floor_le _
  have hK2 : 2 * R < K + 1 := Int.lt_floor_add_one _
  have hK0 : 0 ≤ K := Int.floor_nonneg.2 (by linarith)
  by_contra hcon
  push Not at hcon
  let far := univ.filter fun x : V n => ¬ (lin a x ∈ Icc (-K) K)
  have hfar : 4 * R ^ 2 * (far.card : ℝ) ≤ 2 ^ n * R ^ 2 := by
    calc 4 * R ^ 2 * (far.card : ℝ) = ∑ x ∈ far, 4 * R ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ far, ((lin a x : ℤ) : ℝ) ^ 2 := by
          refine sum_le_sum fun x hx => ?_
          have h := (mem_filter.1 hx).2
          rw [mem_Icc, not_and_or, not_le, not_le] at h
          rcases h with h | h
          · have : lin a x + 1 ≤ -K := h
            have : ((lin a x : ℤ):ℝ) + 1 ≤ -K := by exact_mod_cast this
            nlinarith
          · have : K + 1 ≤ lin a x := h
            have : (K:ℝ) + 1 ≤ ((lin a x : ℤ):ℝ) := by exact_mod_cast this
            nlinarith
      _ ≤ ∑ x : V n, ((lin a x : ℤ) : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = 2 ^ n * ∑ i, (a i : ℝ) ^ 2 := lin_second_moment a
      _ ≤ 2 ^ n * R ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hRsq]
          calc ∑ i, (a i : ℝ) ^ 2 ≤ ∑ _i : Fin n, (M:ℝ) ^ 2 := sum_le_sum fun i _ =>
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha i) 2
            _ = n * M ^ 2 := by simp
  have hfar' : (far.card : ℝ) ≤ 2 ^ n / 4 := by
    have : 0 < R ^ 2 := by positivity
    have h4 : R ^ 2 * (4 * (far.card : ℝ)) ≤ R ^ 2 * 2 ^ n := by linarith
    have := le_of_mul_le_mul_left h4 this
    linarith
  have hnear : ((univ.filter fun x : V n => lin a x ∈ Icc (-K) K).card : ℝ)
      = ∑ w ∈ Icc (-K) K, ((univ.filter fun x : V n => lin a x = w).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := lin a) (t := Icc (-K) K) (fun x hx => by simpa using hx)]
    push_cast
    refine sum_congr rfl fun w hw => ?_
    congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
  have htot : ((univ.filter fun x : V n => lin a x ∈ Icc (-K) K).card : ℝ) + far.card = 2 ^ n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (V n))) (fun x => lin a x ∈ Icc (-K) K)
    have h2 : ((univ : Finset (V n)).card : ℝ) = 2 ^ n := by simp
    rw [← h2]; exact_mod_cast this
  have hcI : ((Icc (-K) K).card : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : ((K + 1 - -K).toNat : ℤ) = 2 * K + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  have hle : 8 * R * ((univ.filter fun x : V n => lin a x ∈ Icc (-K) K).card : ℝ) ≤ (2 * K + 1) * 2 ^ n := by
    rw [hnear, mul_sum, ← hcI, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => (hcon w).le
  have h34 : (3:ℝ) / 4 * 2 ^ n ≤ ((univ.filter fun x : V n => lin a x ∈ Icc (-K) K).card : ℝ) := by linarith
  have pp : (0:ℝ) < 2 ^ n := by positivity
  have := mul_le_mul_of_nonneg_left h34 (show 0 ≤ 8 * R by linarith)
  nlinarith

lemma lin_mem (a : Fin n → ℕ) (w : ℤ) : (fun x : V n => ((lin a x : ℤ) : ℝ) - w) ∈ Deg n 1 := by
  have h2 : (fun x : V n => ((lin a x : ℤ) : ℝ)) ∈ Deg n 1 := by
    have : (fun x : V n => ((lin a x : ℤ) : ℝ)) = ∑ i, (a i : ℝ) • (fun x : V n => sg (x i)) := by
      funext x; rw [lin_cast]; simp
    rw [this]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem i)
  exact (Deg n 1).sub_mem h2 (const_mem (w:ℝ) 1)

lemma neg_sq_mem (a : Fin n → ℕ) (w : ℤ) :
    (fun x : V n => -((((lin a x : ℤ) : ℝ) - w) * (((lin a x : ℤ) : ℝ) - w))) ∈ Deg n 2 := by
  have h := Deg_mul (lin_mem a w) (lin_mem a w)
  exact (Deg n 2).neg_mem h

open Classical in
/-- **The order in Theorem 3 is sharp, already for quadratics.** For every `ρ` there is `c > 0` such that for
every `n ≥ 1` some function of degree at most 2 on the `n`-cube has at least `c 2ⁿ / n^(ρ + 1/2)` points that
beat every other point within Hamming distance `2ρ + 1`. -/
theorem k_flip_sharp (ρ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ f : V n → ℝ, f ∈ Deg n 2 ∧
    c * 2 ^ n ≤ ((univ.filter fun x => IsMaxWithin (2 * ρ + 1) f x).card : ℝ) * ((n:ℝ) ^ ρ * √n) := by
  set E : ℕ := (2 * ρ + 2) * ((ρ + 1) * (2 * (ρ + 2))) ^ ρ with hE
  have hE0 : 0 < E := by positivity
  refine ⟨1 / (8 * E), by positivity, fun n hn => ?_⟩
  obtain ⟨a, ha, hab⟩ := exists_weights ρ n
  have ha' : ∀ i, a i ≤ E * n ^ ρ := by
    intro i; refine (ha i).trans ?_
    rw [hE, mul_assoc, ← mul_pow]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [mul_assoc, mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    nlinarith [Nat.mul_le_mul_left (ρ + 1) (show 1 ≤ n from hn)]
  obtain ⟨w, hw⟩ := exists_level hn a (E * n ^ ρ) (by positivity) ha'
  obtain ⟨f, hf⟩ : ∃ f : V n → ℝ, f = fun x => -((((lin a x : ℤ) : ℝ) - w) * (((lin a x : ℤ) : ℝ) - w)) := ⟨_, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · rw [hf]; exact neg_sq_mem a w
  · have hsub : (univ.filter fun x : V n => lin a x = w) ⊆ univ.filter fun x => IsMaxWithin (2 * ρ + 1) f x := by
      intro x hx
      have hx := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, fun y hy hd => ?_⟩
      have hne : lin a y ≠ w := by
        intro hyw
        have h0 : lin a x - lin a y = 0 := by rw [hx, hyw]; ring
        rw [lin_sub] at h0
        obtain ⟨hA, hB⟩ := hab (univ.filter fun i => x i = true ∧ y i = false)
          (univ.filter fun i => x i = false ∧ y i = true) (by
            rw [disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; exact absurd h2.1 (by simp)) (by
            refine le_trans (le_of_eq ?_) hd
            rw [← card_union_of_disjoint (by
              rw [disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; exact absurd h2.1 (by simp))]
            unfold dist'; congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
            cases x i <;> cases y i <;> simp) (by
            have : (∑ i ∈ univ.filter (fun i => x i = true ∧ y i = false), (a i : ℤ))
              = ∑ i ∈ univ.filter (fun i => x i = false ∧ y i = true), (a i : ℤ) := by omega
            exact_mod_cast this)
        refine hy (funext fun i => ?_)
        have h1 := filter_eq_empty_iff.1 hA (mem_univ i)
        have h2 := filter_eq_empty_iff.1 hB (mem_univ i)
        revert h1 h2; cases x i <;> cases y i <;> simp
      have hne' : ((lin a y : ℤ) : ℝ) - w ≠ 0 := by
        intro h; exact hne (by exact_mod_cast sub_eq_zero.1 h)
      have := mul_self_pos.2 hne'
      simp only [hf, hx, sub_self, mul_zero, neg_zero]; linarith
    have hc : ((univ.filter fun x : V n => lin a x = w).card : ℝ)
        ≤ ((univ.filter fun x => IsMaxWithin (2 * ρ + 1) f x).card : ℝ) := Nat.cast_le.2 (card_le_card hsub)
    have hp : (0:ℝ) ≤ (n:ℝ) ^ ρ * √n := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hp)
    push_cast at hw
    have hE' : (0:ℝ) < 8 * E := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hE']
    linarith

end LocalMax
