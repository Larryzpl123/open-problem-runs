import Ctln.NSum
/-! The network of the n / log n bound and its row sums. -/
namespace CTLN.NGraph
open Finset CTLN.NSum

variable {R : Type*} [CommRing R] {k e ℓ : ℕ}

/-- block neurons: tree `τ`, copy `c`, level `i`, block number `j` -/
abbrev Blk (k : ℕ) := (Fin 2 × Fin 2) × (Σ i : Fin k, Fin (2^(k-i)))
/-- all neurons: ring, blocks, extra neurons, `p`, `r` -/
abbrev V (k e : ℕ) := ZMod (2^(k+1)) ⊕ (Blk k ⊕ (Fin e ⊕ (Fin 16 ⊕ Fin 8)))

/-- the block number of `x` at level `i` in tree `τ` -/
def bl (τ : Fin 2) (x : ZMod (2^(k+1))) (i : ℕ) : ℕ := (x + ((τ:ℕ) : ZMod (2^(k+1)))).val / 2^(i+1)

/-- the arcs: `arc a b` means `N a b = 1` -/
def arc (ℓ : ℕ) : V k e → V k e → Prop
  | .inl x, .inl y => (ℓ ∣ y.val ∧ y ≠ x) ∨ (ℓ ∣ x.val ∧ y = x + 1)
  | .inl x, .inr (.inl b) => (b.2.2:ℕ) ≠ bl b.1.1 x b.2.1 ∧ (b.2.2:ℕ)/2 = bl b.1.1 x b.2.1 / 2
  | .inl _, .inr (.inr (.inr (.inl q))) => (q:ℕ) < 2
  | .inr (.inl b), .inl y => bl b.1.1 y b.2.1 = b.2.2
  | .inr (.inl _), .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inl _)), .inl y => bl 0 y 0 = 0
  | .inr (.inr (.inl _)), .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inr (.inl _))), .inr (.inl b) => b.1 = (0, 0) ∧ (b.2.1:ℕ) = 0 ∧ (b.2.2:ℕ) < 2^(k-1)
  | .inr (.inr (.inr (.inr _))), .inl _ => True
  | .inr (.inr (.inr (.inr _))), .inr (.inl b) =>
      (b.1.1 = 0 ∧ (b.2.2:ℕ) = 0) ∨ (b.1 = (1, 0) ∧ (b.2.1:ℕ) = 0 ∧ (b.2.2:ℕ) < 2^(k-1))
  | _, _ => False

open Classical in
/-- `x` if `P`, else `0`; the decidability instance is hidden -/
noncomputable def wt (P : Prop) (x : R) : R := if P then x else 0
lemma wt_eq (P : Prop) [Decidable P] (x : R) : wt P x = if P then x else 0 := by unfold wt; congr
lemma wt_true (x : R) : wt True x = x := by simp [wt]
lemma wt_false (x : R) : wt False x = 0 := by simp [wt]

/-- row of `N` applied to `u` -/
noncomputable def rs (ℓ : ℕ) (u : V k e → R) (a : V k e) : R := ∑ w, wt (arc ℓ a w) (u w)

lemma arc_self (hℓ : 2 ≤ ℓ) (a : V k e) : ¬ arc ℓ a a := by
  rcases a with x | b | q | q | q <;> simp only [arc, not_false_eq_true]
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · exact h rfl
  · have h1 : (1 : ZMod (2^(k+1))) = 0 := by linear_combination -h
    have := congrArg ZMod.val h1
    rw [val_one', ZMod.val_zero] at this; omega

lemma sum_blk (f : Blk k → R) : ∑ b, f b = ∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)), f (c, ⟨i, j⟩) := by
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun c _ => ?_; rw [Fintype.sum_sigma]

lemma succ_not_hub (hℓ : 2 ≤ ℓ) (hd : ℓ ∣ 2^(k+1)) {x : ZMod (2^(k+1))} (hx : ℓ ∣ x.val) : ¬ ℓ ∣ (x+1).val := by
  intro h
  rw [ZMod.val_add, val_one', Nat.dvd_mod_iff hd] at h
  have := (Nat.dvd_add_right hx).1 h
  have := Nat.le_of_dvd one_pos this; omega

open Classical in
lemma hub_sum (hℓ : 2 ≤ ℓ) (hd : ℓ ∣ 2^(k+1)) (g : ZMod (2^(k+1)) → R) (x : ZMod (2^(k+1))) :
    ∑ y, (if (ℓ ∣ y.val ∧ y ≠ x) ∨ (ℓ ∣ x.val ∧ y = x + 1) then g y else 0)
      = (∑ y, if ℓ ∣ y.val then g y else 0) - (if ℓ ∣ x.val then g x - g (x+1) else 0) := by
  have h : ∀ y, (if (ℓ ∣ y.val ∧ y ≠ x) ∨ (ℓ ∣ x.val ∧ y = x + 1) then g y else 0)
      = (if ℓ ∣ y.val then g y else 0) - (if y = x then (if ℓ ∣ x.val then g y else 0) else 0)
        + (if y = x + 1 then (if ℓ ∣ x.val then g y else 0) else 0) := by
    intro y
    have hne : x ≠ x + 1 := by
      intro h
      have h1 : (1 : ZMod (2^(k+1))) = 0 := by linear_combination -h
      have := congrArg ZMod.val h1
      rw [val_one', ZMod.val_zero] at this; omega
    by_cases h1 : y = x
    · subst h1; by_cases h2 : ℓ ∣ y.val <;> simp [h2, hne]
    · by_cases h3 : y = x + 1
      · subst h3
        by_cases h2 : ℓ ∣ x.val
        · simp [h2, succ_not_hub hℓ hd h2, h1]
        · simp [h2, h1]
      · simp [h1, h3]
  rw [sum_congr rfl fun y _ => h y, sum_add_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  split_ifs <;> ring

lemma sum_fin_lt {n m : ℕ} (h : m ≤ n) (c : R) : ∑ j : Fin n, (if (j:ℕ) < m then c else 0) = m * c := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then c else 0) n, sum_ite_card]
  congr 3
  have : (range n).filter (fun j => j < m) = range m := by ext j; simp; omega
  rw [this, card_range]

/-! general rows -/
lemma rs_v (hℓ : 2 ≤ ℓ) (hd : ℓ ∣ 2^(k+1)) (u : V k e → R) (x : ZMod (2^(k+1))) :
    rs ℓ u (.inl x) = (∑ y : ZMod (2^(k+1)), if ℓ ∣ y.val then u (.inl y) else 0)
      - (if ℓ ∣ x.val then u (.inl x) - u (.inl (x+1)) else 0)
      + (∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)),
          if ((j:ℕ) ≠ bl c.1 x i ∧ (j:ℕ)/2 = bl c.1 x i / 2) then u (.inr (.inl (c, ⟨i, j⟩))) else 0)
      + ∑ q : Fin 16, if (q:ℕ) < 2 then u (.inr (.inr (.inr (.inl q)))) else 0 := by
  simp only [rs, Fintype.sum_sum_type, arc, wt_false, sum_const_zero, add_zero, zero_add]
  simp only [wt_eq]
  rw [hub_sum hℓ hd (fun y => u (.inl y)) x, sum_blk]
  ring

lemma rs_b (u : V k e → R) (b : Blk k) :
    rs ℓ u (.inr (.inl b)) = (∑ y : ZMod (2^(k+1)), if bl b.1.1 y b.2.1 = b.2.2 then u (.inl y) else 0)
      + ∑ q : Fin 8, u (.inr (.inr (.inr (.inr q)))) := by
  simp only [rs, Fintype.sum_sum_type, arc, wt_false, wt_true, sum_const_zero, add_zero, zero_add]
  simp only [wt_eq]

lemma rs_e (u : V k e → R) (b : Fin e) :
    rs ℓ u (.inr (.inr (.inl b))) = (∑ y : ZMod (2^(k+1)), if bl 0 y 0 = 0 then u (.inl y) else 0)
      + ∑ q : Fin 8, u (.inr (.inr (.inr (.inr q)))) := by
  simp only [rs, Fintype.sum_sum_type, arc, wt_false, wt_true, sum_const_zero, add_zero, zero_add]
  simp only [wt_eq]

lemma rs_p (u : V k e → R) (b : Fin 16) :
    rs ℓ u (.inr (.inr (.inr (.inl b)))) = ∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)),
      if (c = (0, 0) ∧ (i:ℕ) = 0 ∧ (j:ℕ) < 2^(k-1)) then u (.inr (.inl (c, ⟨i, j⟩))) else 0 := by
  simp only [rs, Fintype.sum_sum_type, arc, wt_false, wt_true, sum_const_zero, add_zero, zero_add]
  simp only [wt_eq]
  rw [sum_blk]

lemma rs_r (u : V k e → R) (b : Fin 8) :
    rs ℓ u (.inr (.inr (.inr (.inr b)))) = (∑ y, u (.inl y)) + ∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)),
      if ((c.1 = 0 ∧ (j:ℕ) = 0) ∨ (c = (1, 0) ∧ (i:ℕ) = 0 ∧ (j:ℕ) < 2^(k-1))) then u (.inr (.inl (c, ⟨i, j⟩))) else 0 := by
  simp only [rs, Fintype.sum_sum_type, arc, wt_false, wt_true, sum_const_zero, add_zero, zero_add]
  simp only [wt_eq]
  rw [sum_blk]

/-! class-constant vectors -/
/-- value `v` on the ring, `α + γ 2^i` on level `i`, `α + γ` on the extra neurons, `p`, `r` -/
def cls (v α γ p r : R) : V k e → R
  | .inl _ => v
  | .inr (.inl b) => α + γ * 2^(b.2.1:ℕ)
  | .inr (.inr (.inl _)) => α + γ
  | .inr (.inr (.inr (.inl _))) => p
  | .inr (.inr (.inr (.inr _))) => r

variable (v α γ p r : R)

lemma geo : ∑ i : Fin k, (α + γ * 2^(i:ℕ)) = k * α + (2^k - 1) * γ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => α + γ * 2^i) k]
  induction k with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma bl_lt (τ : Fin 2) (x : ZMod (2^(k+1))) (i : Fin k) : bl τ x i < 2^(k-i) := by
  rw [bl, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  have : k - (i:ℕ) + (i+1) = k+1 := by have := i.2; omega
  rw [this]; exact ZMod.val_lt _

lemma two_dvd (i : Fin k) : 2 ∣ 2^(k-(i:ℕ)) := dvd_pow_self 2 (by have := i.2; omega)

lemma bl_sum (τ : Fin 2) (i j : ℕ) (g : ZMod (2^(k+1)) → R) :
    (∑ y : ZMod (2^(k+1)), if bl τ y i = j then g y else 0)
      = ∑ y : ZMod (2^(k+1)), if y.val/2^(i+1) = j then g (y - ((τ:ℕ) : ZMod (2^(k+1)))) else 0 := by
  rw [← Equiv.sum_comp (Equiv.addRight ((τ:ℕ) : ZMod (2^(k+1))))
    (fun y : ZMod (2^(k+1)) => if y.val/2^(i+1) = j then g (y - ((τ:ℕ) : ZMod (2^(k+1)))) else 0)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rfl

/-- the block neurons seen from the ring, when their values are block sums plus a constant -/
lemma blk_ring (g : ZMod (2^(k+1)) → R) (K : R) (x : ZMod (2^(k+1))) :
    (∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)), if ((j:ℕ) ≠ bl c.1 x i ∧ (j:ℕ)/2 = bl c.1 x i / 2) then
        (∑ y : ZMod (2^(k+1)), if bl c.1 y i = j then g y else 0) + K else 0)
      = 4 * (∑ y, g y) - 2 * (2 * g x + g (x+1) + g (x-1)) + 4 * k * K := by
  have h : ∀ τ : Fin 2, (∑ i : Fin k, ∑ j : Fin (2^(k-i)), if ((j:ℕ) ≠ bl τ x i ∧ (j:ℕ)/2 = bl τ x i / 2) then
        (∑ y : ZMod (2^(k+1)), if bl τ y i = j then g y else 0) + K else 0)
      = (∑ y, g y) - T (fun y => g (y - ((τ:ℕ) : ZMod (2^(k+1))))) (x + ((τ:ℕ) : ZMod (2^(k+1)))) 1 + k * K := by
    intro τ
    have h1 : (∑ y, g y) = ∑ y, g (y - ((τ:ℕ) : ZMod (2^(k+1)))) :=
      ((Equiv.subRight ((τ:ℕ) : ZMod (2^(k+1)))).sum_comp g).symm
    rw [h1, ← sib_all]
    have h2 : (k:R) * K = ∑ i : Fin k, ∑ j : Fin (2^(k-i)), if ((j:ℕ) ≠ bl τ x i ∧ (j:ℕ)/2 = bl τ x i / 2) then K else 0 := by
      rw [sum_congr rfl fun i _ => sib_sum (bl_lt τ x i) (two_dvd i) K]; simp
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [bl_sum]
    by_cases h : ((j:ℕ) ≠ bl τ x i ∧ (j:ℕ)/2 = bl τ x i / 2)
    · rw [if_pos h, if_pos h]; exact congrArg (· + K) (if_pos h).symm
    · rw [if_neg h, if_neg h, add_zero]; exact (if_neg h).symm
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, h]
  have := two_trees g x
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, add_zero]
  linear_combination (-2) * this

lemma bl_card (τ : Fin 2) (i : Fin k) (j : Fin (2^(k-i))) :
    (∑ y : ZMod (2^(k+1)), if bl τ y i = j then v else 0) = 2^((i:ℕ)+1) * v := by
  rw [bl_sum, sum_val (fun n => if n/2^((i:ℕ)+1) = j then v else 0), sum_ite_card, block_card (by positivity)]
  · push_cast; ring
  · have h1 : (j:ℕ) + 1 ≤ 2^(k-i) := j.2
    calc (j:ℕ) * 2^((i:ℕ)+1) + 2^((i:ℕ)+1) = (j+1) * 2^((i:ℕ)+1) := by ring
      _ ≤ 2^(k-i) * 2^((i:ℕ)+1) := Nat.mul_le_mul_right _ h1
      _ = 2^(k+1) := by rw [← pow_add]; congr 1; have := i.2; omega

lemma rs_v_cls {H : ℕ} (hℓ : 2 ≤ ℓ) (hH : 2^(k+1) = ℓ * H) (x : ZMod (2^(k+1))) :
    rs (e := e) ℓ (cls v α γ p r) (.inl x) = H * v + (4*k*α + 4*(2^k-1)*γ) + 2*p := by
  rw [rs_v hℓ ⟨H, hH⟩]
  have h1 : (∑ y : ZMod (2^(k+1)), if ℓ ∣ y.val then v else 0) = H * v := by
    rw [sum_val (fun n => if ℓ ∣ n then v else 0), sum_ite_card]
    congr 2; rw [hH]; exact hub_card (by omega)
  simp only [cls, sub_self, ite_self, sub_zero]
  rw [h1, sum_fin_lt (by norm_num)]
  have h2 : ∀ (c : Fin 2 × Fin 2) (i : Fin k), (∑ j : Fin (2^(k-i)),
      if ((j:ℕ) ≠ bl c.1 x i ∧ (j:ℕ)/2 = bl c.1 x i / 2) then α + γ * 2^(i:ℕ) else 0) = α + γ * 2^(i:ℕ) :=
    fun c i => sib_sum (bl_lt _ _ _) (two_dvd i) _
  simp only [h2, geo, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma rs_b_cls (b : Blk k) :
    rs (e := e) ℓ (cls v α γ p r) (.inr (.inl b)) = 2^((b.2.1:ℕ)+1) * v + 8*r := by
  rw [rs_b]; simp only [cls]; rw [bl_card]; simp

lemma rs_e_cls (hk : 0 < k) (b : Fin e) : rs ℓ (cls (k := k) v α γ p r) (.inr (.inr (.inl b))) = 2 * v + 8*r := by
  rw [rs_e]; simp only [cls]
  have := bl_card v (0 : Fin 2) (⟨0, hk⟩ : Fin k) ⟨0, by positivity⟩
  simp only at this
  rw [this]; simp

lemma lvl0 (hk : 0 < k) (f : (i : Fin k) → Fin (2^(k-i)) → R) (P : (i : Fin k) → Fin (2^(k-i)) → Prop) [∀ i j, Decidable (P i j)] :
    ∑ i : Fin k, ∑ j : Fin (2^(k-i)), (if ((i:ℕ) = 0 ∧ P i j) then f i j else 0)
      = ∑ j : Fin (2^(k-((⟨0, hk⟩ : Fin k):ℕ))), if P ⟨0, hk⟩ j then f ⟨0, hk⟩ j else 0 := by
  rw [sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp
  · intro i _ hi
    have : (i:ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

lemma low (hk : 0 < k) : ∑ i : Fin k, ∑ j : Fin (2^(k-i)), (if ((i:ℕ) = 0 ∧ (j:ℕ) < 2^(k-1)) then α + γ * 2^(i:ℕ) else 0)
    = 2^(k-1) * (α + γ) := by
  rw [lvl0 hk (fun i _ => α + γ * 2^(i:ℕ)) (fun _ j => (j:ℕ) < 2^(k-1))]
  simp only
  rw [sum_fin_lt (Nat.pow_le_pow_right (by norm_num) (by omega))]; push_cast; ring

lemma rs_p_cls (hk : 0 < k) (b : Fin 16) :
    rs (e := e) ℓ (cls (k := k) v α γ p r) (.inr (.inr (.inr (.inl b)))) = 2^(k-1) * (α + γ) := by
  rw [rs_p, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [cls]
  rw [← low α γ hk]; simp

lemma zero_sum (i : Fin k) (c : R) : ∑ j : Fin (2^(k-i)), (if (j:ℕ) = 0 then c else 0) = c := by
  rw [sum_eq_single (⟨0, by positivity⟩ : Fin (2^(k-i))) (fun j _ hj => if_neg fun h => hj (Fin.ext h)) (by simp)]; simp

lemma rs_r_cls (hk : 0 < k) (b : Fin 8) :
    rs (e := e) ℓ (cls (k := k) v α γ p r) (.inr (.inr (.inr (.inr b))))
      = 2^(k+1) * v + (2*k*α + 2*(2^k-1)*γ) + 2^(k-1) * (α + γ) := by
  rw [rs_r, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [cls]
  have h := low α γ hk
  have h0 : ∀ i : Fin k, ∑ j : Fin (2^(k-i)), (if (j:ℕ) = 0 then α + γ * 2^(i:ℕ) else 0) = α + γ * 2^(i:ℕ) :=
    fun i => zero_sum i _
  simp [h, h0, geo]
  ring

lemma tot_cls (hk : 0 < k) : ∑ w, cls (k := k) (e := e) v α γ p r w
    = 2^(k+1) * v + ((8*2^k - 8 + e) * α + (4*k*2^k + e) * γ) + 16*p + 8*r := by
  simp only [Fintype.sum_sum_type, cls, sum_blk, sum_const, card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_prod]
  have h : ∑ i : Fin k, ((2^(k-(i:ℕ)) : ℕ) : R) * (α + γ * 2^(i:ℕ)) = (2*2^k - 2) * α + k * 2^k * γ := by
    have h1 : ∀ i : Fin k, ((2^(k-(i:ℕ)) : ℕ) : R) * (α + γ * 2^(i:ℕ)) = 2^(k-(i:ℕ)) * α + 2^k * γ := by
      intro i
      have : (2:R)^k = 2^(k-(i:ℕ)) * 2^(i:ℕ) := by rw [← pow_add]; congr 1; have := i.2; omega
      rw [this]; push_cast; ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← sum_mul]
    have h2 : ∑ i : Fin k, (2:R)^(k-(i:ℕ)) = 2*2^k - 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (2:R)^(k-i)) k]
      clear h1 hk
      induction k with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ', sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right], ih]
        simp; ring
    rw [h2]; simp; ring
  rw [h]; push_cast; ring

end CTLN.NGraph
