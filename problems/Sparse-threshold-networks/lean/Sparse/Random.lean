import Sparse.Chain

/-!
# Averaging over random nested sets

`Om n K M = Fin n → Fin K → Fin M`; `lev k ω` is the set of `u` with `ω u j = 0` for all `j < k`.
For uniform `ω`, each `u` lies in `lev k ω` with probability `M^{-k}`.
-/

open Finset BigOperators Real

namespace Sparse

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {n K M : ℕ} [NeZero M]

abbrev Om (n K M : ℕ) := Fin n → Fin K → Fin M

def lev (k : ℕ) (ω : Om n K M) : Finset (Fin n) :=
  univ.filter fun u => ∀ j : Fin K, (j:ℕ) < k → ω u j = 0

def upd (u : Fin n) (j : Fin K) (c : Fin M) (ω : Om n K M) : Om n K M :=
  Function.update ω u (Function.update (ω u) j c)

lemma upd_same (u : Fin n) (j : Fin K) (c : Fin M) (ω : Om n K M) : upd u j c ω u j = c := by simp [upd]

lemma upd_ne (u : Fin n) (j : Fin K) (c : Fin M) (ω : Om n K M) (u' : Fin n) (j' : Fin K)
    (h : ¬ (u' = u ∧ j' = j)) : upd u j c ω u' j' = ω u' j' := by
  unfold upd
  by_cases hu : u' = u
  · subst hu; have : j' ≠ j := fun e => h ⟨rfl, e⟩
    simp [this]
  · simp [hu]

lemma upd_upd (u : Fin n) (j : Fin K) (c d : Fin M) (ω : Om n K M) : upd u j c (upd u j d ω) = upd u j c ω := by
  funext u' j'; by_cases h : u' = u ∧ j' = j
  · rw [h.1, h.2, upd_same, upd_same]
  · rw [upd_ne _ _ _ _ _ _ h, upd_ne _ _ _ _ _ _ h, upd_ne _ _ _ _ _ _ h]

lemma upd_self (u : Fin n) (j : Fin K) (ω : Om n K M) : upd u j (ω u j) ω = ω := by
  funext u' j'; by_cases h : u' = u ∧ j' = j
  · rw [h.1, h.2, upd_same]
  · rw [upd_ne _ _ _ _ _ _ h]

def shift (u : Fin n) (j : Fin K) (c : Fin M) : Om n K M ≃ Om n K M where
  toFun ω := upd u j (ω u j + c) ω
  invFun ω := upd u j (ω u j - c) ω
  left_inv ω := by simp only [upd_same, upd_upd, add_sub_cancel_right, upd_self]
  right_inv ω := by simp only [upd_same, upd_upd, sub_add_cancel, upd_self]

lemma thin1 (Φ : Om n K M → ℝ) (u : Fin n) (j : Fin K) (h : ∀ c ω, Φ (upd u j c ω) = Φ ω) :
    (M:ℝ) * ∑ ω, Φ ω * (if ω u j = 0 then 1 else 0) = ∑ ω, Φ ω := by
  have e : ∀ c : Fin M, ∑ ω, Φ ω * (if ω u j = 0 then 1 else 0) = ∑ ω, Φ ω * (if ω u j = c then 1 else 0) := by
    intro c
    rw [← (shift u j c).sum_comp fun ω => Φ ω * (if ω u j = c then 1 else 0)]
    refine sum_congr rfl fun ω _ => ?_
    simp only [shift, Equiv.coe_fn_mk, h, upd_same, add_eq_right]
  calc (M:ℝ) * ∑ ω, Φ ω * (if ω u j = 0 then 1 else 0)
      = ∑ _c : Fin M, ∑ ω, Φ ω * (if ω u j = 0 then 1 else 0) := by simp
    _ = ∑ c : Fin M, ∑ ω, Φ ω * (if ω u j = c then 1 else 0) := sum_congr rfl fun c _ => e c
    _ = ∑ ω, ∑ c : Fin M, Φ ω * (if ω u j = c then 1 else 0) := sum_comm
    _ = ∑ ω, Φ ω := by
        refine sum_congr rfl fun ω _ => ?_
        rw [← mul_sum]; simp

lemma lev_upd (k : ℕ) (u u' : Fin n) (j : Fin K) (c : Fin M) (ω : Om n K M) (h : k ≤ j ∨ u' ≠ u) :
    u' ∈ lev k (upd u j c ω) ↔ u' ∈ lev k ω := by
  simp only [lev, mem_filter, mem_univ, true_and]
  refine forall_congr' fun j' => ?_
  have key : (j':ℕ) < k → upd u j c ω u' j' = ω u' j' := fun hj' => upd_ne _ _ _ _ _ _ (by
    rintro ⟨a, b⟩
    rcases h with h | h
    · subst b; omega
    · exact h a)
  constructor <;> intro H hj' <;> have := H hj'
  · rwa [key hj'] at this
  · rwa [key hj']

lemma lev_succ (k : ℕ) (hk : k < K) (u : Fin n) (ω : Om n K M) :
    u ∈ lev (k+1) ω ↔ u ∈ lev k ω ∧ ω u ⟨k, hk⟩ = 0 := by
  simp only [lev, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h ⟨k, hk⟩ (by simp)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · have : j = ⟨k, hk⟩ := Fin.ext h
      rw [this]; exact h2

/-- Thinning from level `a` to level `b`. -/
lemma thin (Φ : Om n K M → ℝ) (u : Fin n) (a : ℕ)
    (h : ∀ j : Fin K, a ≤ j → ∀ c ω, Φ (upd u j c ω) = Φ ω) :
    ∀ m, a + m ≤ K → (M:ℝ) ^ m * ∑ ω, Φ ω * (if u ∈ lev (a+m) ω then 1 else 0)
      = ∑ ω, Φ ω * (if u ∈ lev a ω then 1 else 0) := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [← ih (by omega), pow_succ, mul_assoc]; congr 1
    rw [← thin1 (fun ω => Φ ω * (if u ∈ lev (a+m) ω then 1 else 0)) u ⟨a+m, by omega⟩ (fun c ω => by
      rw [h _ (by simp)]; simp only [lev_upd (a+m) u u ⟨a+m, by omega⟩ c ω (Or.inl le_rfl)])]
    congr 1; refine sum_congr rfl fun ω _ => ?_
    have := lev_succ (a+m) (by omega) u ω
    rw [← add_assoc]; simp only [this]
    by_cases h1 : u ∈ lev (a+m) ω <;> by_cases h2 : ω u ⟨a+m, by omega⟩ = 0 <;> simp [h1, h2]

lemma lev_zero (ω : Om n K M) : lev 0 ω = univ := by simp [lev]

lemma lev_anti (k : ℕ) (ω : Om n K M) : lev (k+1) ω ⊆ lev k ω := by
  intro u; simp only [lev, mem_filter, mem_univ, true_and]
  exact fun h j hj => h j (by omega)

/-- Average share of the squared weights that survives. -/
lemma ratio_le (w : Fin n → ℝ) (A : Finset (Fin n)) (k m : ℕ) (hm : k + m ≤ K) :
    (M:ℝ) ^ m * ∑ ω : Om n K M, nsq w (A ∩ lev (k+m) ω) / nsq w (A ∩ lev k ω)
      ≤ Fintype.card (Om n K M) := by
  classical
  have ex : ∀ (l : ℕ) (ω : Om n K M), nsq w (A ∩ lev l ω) = ∑ u ∈ A, w u ^ 2 * (if u ∈ lev l ω then 1 else 0) := by
    intro l ω; unfold nsq
    rw [← filter_mem_eq_inter, sum_filter]; refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have e : ∀ l, ∑ ω : Om n K M, nsq w (A ∩ lev l ω) / nsq w (A ∩ lev k ω)
      = ∑ u ∈ A, ∑ ω : Om n K M, w u ^ 2 / nsq w (A ∩ lev k ω) * (if u ∈ lev l ω then 1 else 0) := by
    intro l; rw [sum_comm]; refine sum_congr rfl fun ω _ => ?_
    rw [ex l ω, sum_div]; refine sum_congr rfl fun u _ => ?_
    ring
  have inv : ∀ (u : Fin n) (j : Fin K), k ≤ j → ∀ c (ω : Om n K M), lev k (upd u j c ω) = lev k ω := by
    intro u j hj c ω; ext u'; exact lev_upd k u u' j c ω (Or.inl hj)
  rw [e, mul_sum]
  calc ∑ u ∈ A, (M:ℝ) ^ m * ∑ ω : Om n K M, w u ^ 2 / nsq w (A ∩ lev k ω) * (if u ∈ lev (k+m) ω then 1 else 0)
      = ∑ u ∈ A, ∑ ω : Om n K M, w u ^ 2 / nsq w (A ∩ lev k ω) * (if u ∈ lev k ω then 1 else 0) :=
        sum_congr rfl fun u _ => thin (fun ω => w u ^ 2 / nsq w (A ∩ lev k ω)) u k
          (fun j hj c ω => by rw [inv u j hj]) m hm
    _ = ∑ ω : Om n K M, nsq w (A ∩ lev k ω) / nsq w (A ∩ lev k ω) := (e k).symm
    _ ≤ ∑ _ω : Om n K M, (1:ℝ) := sum_le_sum fun ω _ => div_self_le_one _
    _ = _ := by simp

/-- Predicting all hidden neurons at once costs at most the total loss. -/
lemma loss_avg (S : Finset (V n)) (A : Fin n → Finset (Fin n)) (hA : ∀ v, v ∉ A v) (k : ℕ) (hk : k ≤ K) :
    ∑ v, ∑ ω : Om n K M, loss S (A v \ lev k ω) v ≤ (M:ℝ) ^ k * (Fintype.card (Om n K M) * total S) := by
  classical
  have e : ∀ v, ∑ ω : Om n K M, loss S (A v \ lev k ω) v
      = (M:ℝ) ^ k * ∑ ω : Om n K M, loss S (A v \ lev k ω) v * (if v ∈ lev k ω then 1 else 0) := by
    intro v
    have := thin (M := M) (K := K) (fun ω => loss S (A v \ lev k ω) v) v 0 (fun j _ c ω => by
      congr 1; ext u'; simp only [mem_sdiff]
      by_cases h : u' = v
      · subst h; simp [hA u']
      · rw [lev_upd k v u' j c ω (Or.inr h)]) k (by omega)
    simp only [zero_add, lev_zero, mem_univ, if_true, mul_one] at this
    exact this.symm
  simp only [e]; rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ ω : Om n K M, ∑ v, loss S (A v \ lev k ω) v * (if v ∈ lev k ω then 1 else 0)
      ≤ ∑ _ω : Om n K M, total S := by
        refine sum_le_sum fun ω _ => ?_
        refine le_trans ?_ (sum_loss_le S (lev k ω)ᶜ)
        rw [compl_compl, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ lev k ω)]
        have z : ∑ v ∈ univ.filter (fun v => ¬ v ∈ lev k ω),
            loss S (A v \ lev k ω) v * (if v ∈ lev k ω then 1 else 0) = 0 :=
          sum_eq_zero fun v hv => by rw [if_neg (mem_filter.1 hv).2, mul_zero]
        rw [z, add_zero, filter_mem_eq_inter, univ_inter]
        refine sum_le_sum fun v hv => ?_
        rw [if_pos hv, mul_one]
        exact loss_mono S (fun i hi => by
          rw [mem_compl]; exact (mem_sdiff.1 hi).2) v
    _ = _ := by simp

end Sparse
