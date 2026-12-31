import Sparse.Final

/-!
# Bounds by out-degrees and by the number of connections

`out_degree_bound`: at most `2 ^ (n - ∑ v, (1/2 - ε) log₂ (m v) / m v)` fixed points, where `m v` is the larger of `K` and
the number of outputs of `v`, and `K` depends only on `ε`.
`average_bound`: at most `2 ^ (n (1 - (1/2 - ε) log₂ d / d))` if there are at most `n d` connections, for `d` large.
-/

open Finset BigOperators Real Filter

namespace Sparse

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Fixing the states of a set `U` of neurons -/

/-- The points of `S` that agree with `z` on `U`. -/
def slice (S : Finset (V n)) (U : Finset (Fin n)) (z : V n) : Finset (V n) := S.filter fun x => ∀ i ∈ U, x i = z i

lemma slice_card (S : Finset (V n)) (U : Finset (Fin n)) (z : V n) : ((slice S U z).card : ℝ) = cnt S U z := by
  unfold slice cnt; rw [sum_boole]

lemma slice_sum (S : Finset (V n)) (U : Finset (Fin n)) (h : V n → ℝ) :
    ∑ z ∈ S, (cnt S U z)⁻¹ * ∑ x ∈ slice S U z, h x = ∑ x ∈ S, h x := by
  unfold slice
  simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have e : ∀ z ∈ S, (if ∀ i ∈ U, x i = z i then (cnt S U z)⁻¹ * h x else 0)
      = (if ∀ i ∈ U, z i = x i then (1:ℝ) else 0) * ((cnt S U x)⁻¹ * h x) := by
    intro z _
    by_cases k : ∀ i ∈ U, x i = z i
    · rw [if_pos k, if_pos (fun i hi => (k i hi).symm), cnt_congr S k, one_mul]
    · rw [if_neg k, if_neg (fun k' => k fun i hi => (k' i hi).symm), zero_mul]
  rw [sum_congr rfl e, ← sum_mul]
  have : ∑ z ∈ S, (if ∀ i ∈ U, z i = x i then (1:ℝ) else 0) = cnt S U x := rfl
  rw [this, ← mul_assoc, mul_inv_cancel₀ (cnt_pos U hx).ne', one_mul]

lemma slice_cnt (S : Finset (V n)) (U B : Finset (Fin n)) {z x : V n} (hx : x ∈ slice S U z) :
    cnt (slice S U z) B x = cnt S (U ∪ B) x := by
  have hx := (mem_filter.1 hx).2
  unfold slice cnt; rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
  by_cases k : ∀ i ∈ U, y i = z i
  · rw [if_pos k]
    have : (∀ i ∈ B, y i = x i) ↔ (∀ i ∈ U ∪ B, y i = x i) := by
      constructor
      · intro h i hi; rcases mem_union.1 hi with hi | hi
        · rw [k i hi, hx i hi]
        · exact h i hi
      · exact fun h i hi => h i (mem_union_right _ hi)
    simp only [this]
  · rw [if_neg k, if_neg]
    intro h; exact k fun i hi => (h i (mem_union_left _ hi)).trans (hx i hi)

lemma slice_deficit (S : Finset (V n)) (U B : Finset (Fin n)) :
    ∑ z ∈ S, (cnt S U z)⁻¹ * deficit (slice S U z) B = bdef S U B := by
  have e : ∀ z ∈ S, deficit (slice S U z) B
      = ∑ x ∈ slice S U z, (B.card * log 2 - log (cnt S U x) + log (cnt S (U ∪ B) x)) := by
    intro z _
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have a : ∑ x ∈ slice S U z, log (cnt S U x) = (slice S U z).card * log (slice S U z).card := by
      rw [sum_congr rfl (g := fun _ => log ((slice S U z).card : ℝ)), sum_const, nsmul_eq_mul]
      intro x hx; rw [slice_card, cnt_congr S (mem_filter.1 hx).2]
    have b : ∑ x ∈ slice S U z, log (cnt S (U ∪ B) x) = G (slice S U z) B :=
      sum_congr rfl fun x hx => by rw [slice_cnt S U B hx]
    rw [a, b]; unfold deficit; ring
  rw [sum_congr rfl fun z hz => by rw [e z hz], slice_sum]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]; unfold bdef G; ring

lemma slice_loss (S : Finset (V n)) (U B : Finset (Fin n)) (v : Fin n) :
    ∑ z ∈ S, (cnt S U z)⁻¹ * loss (slice S U z) B v = loss S (U ∪ B) v := by
  have e : ∀ z ∈ S, loss (slice S U z) B v
      = ∑ x ∈ slice S U z, (log 2 - log (cnt S (U ∪ B) x) + log (cnt S (insert v (U ∪ B)) x)) := by
    intro z _
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have b : ∀ B, ∑ x ∈ slice S U z, log (cnt S (U ∪ B) x) = G (slice S U z) B := fun B =>
      sum_congr rfl fun x hx => by rw [slice_cnt S U B hx]
    rw [← union_insert, b, b]; unfold loss; ring
  rw [sum_congr rfl fun z hz => by rw [e z hz], slice_sum]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]; unfold loss G; ring

/-- The sharp local lemma when the states of the neurons in `U` are known. -/
lemma sharp_vertex_cond (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A U : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) (M : ℕ) [NeZero M] (M8 : 8 ≤ M)
    (ε Λ : ℝ) (e0 : 0 < ε) (e1 : ε < 1/2) (hΛ : 4 * log 2 / ε ≤ Λ)
    (N1 : (22 / ε * √Λ + 1) / √((M/4 : ℕ):ℝ) ≤ exp (-((1/2 - ε/2) * Λ)))
    (N2 : 2 * ((√(1 + ((M:ℝ)/4 - 1) / (2 * (22 / ε * √Λ) ^ 2)))⁻¹ + 1.5 * exp (-((22 / ε * √Λ) ^ 2 / 4))) ≤ exp (-((1/2 - ε/2) * Λ))) :
    (1/2 - ε) * Λ * S.card ≤ bdef S U (A \ U) + 10 / ε * Λ / ((Fintype.card (Om n 1 M) : ℕ) : ℝ) *
      ∑ ω : Om n 1 M, loss S (U ∪ ((A \ U) \ lev 1 ω)) v := by
  set c := 10 / ε * Λ / ((Fintype.card (Om n 1 M) : ℕ) : ℝ) with hc
  have one : ∀ z ∈ S, (1/2 - ε) * Λ * ((cnt S U z)⁻¹ * ∑ _x ∈ slice S U z, (1:ℝ)) ≤ (cnt S U z)⁻¹ * deficit (slice S U z) (A \ U)
      + c * ∑ ω : Om n 1 M, (cnt S U z)⁻¹ * loss (slice S U z) ((A \ U) \ lev 1 ω) v := by
    intro z hz
    have s := sharp_vertex (slice S U z) w (θ - fld w (A ∩ U) z) (A \ U) v (fun h => hv (mem_sdiff.1 h).1) (fun x hx => by
      have hx := mem_filter.1 hx
      have e : fld w A x = fld w (A \ U) x + fld w (A ∩ U) x := by unfold fld; exact sum_split _ A U
      have e2 : fld w (A ∩ U) x = fld w (A ∩ U) z := fld_congr w fun i hi => hx.2 i (mem_inter.1 hi).2
      rw [hS x hx.1, e, e2]; constructor <;> intro <;> linarith) M M8 ε Λ e0 e1 hΛ N1 N2
    have p : 0 ≤ (cnt S U z)⁻¹ := inv_nonneg.2 (cnt_nonneg _ _ _)
    have := mul_le_mul_of_nonneg_left s p
    rw [← hc] at this
    rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    linarith
  have t := sum_le_sum one
  rw [← mul_sum, slice_sum, sum_add_distrib, slice_deficit, ← mul_sum, sum_comm] at t
  simp only [slice_loss, sum_const, nsmul_eq_mul, mul_one] at t
  exact t

/-- Predicting the hidden neurons of `W` at once when the states outside `W` are known. -/
lemma loss_avg_cond {M : ℕ} [NeZero M] (S : Finset (V n)) (A : Fin n → Finset (Fin n)) (hA : ∀ v, v ∉ A v) (W : Finset (Fin n)) :
    ∑ v ∈ W, ∑ ω : Om n 1 M, loss S (Wᶜ ∪ ((A v \ Wᶜ) \ lev 1 ω)) v ≤ (M:ℝ) * (Fintype.card (Om n 1 M) * total S) := by
  classical
  have e : ∀ v ∈ W, ∑ ω : Om n 1 M, loss S (Wᶜ ∪ ((A v \ Wᶜ) \ lev 1 ω)) v
      = (M:ℝ) * ∑ ω : Om n 1 M, loss S (Wᶜ ∪ ((A v \ Wᶜ) \ lev 1 ω)) v * (if v ∈ lev 1 ω then 1 else 0) := by
    intro v hv
    have := thin (M := M) (K := 1) (fun ω => loss S (Wᶜ ∪ ((A v \ Wᶜ) \ lev 1 ω)) v) v 0 (fun j _ c ω => by
      congr 1; ext u'; simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases h : u' = v
      · subst h; simp [hA u']
      · rw [lev_upd 1 v u' j c ω (Or.inr h)]) 1 (by omega)
    simp only [zero_add, lev_zero, mem_univ, if_true, mul_one, pow_one] at this
    exact this.symm
  rw [sum_congr rfl e, ← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ ω : Om n 1 M, ∑ v ∈ W, loss S (Wᶜ ∪ ((A v \ Wᶜ) \ lev 1 ω)) v * (if v ∈ lev 1 ω then 1 else 0)
      ≤ ∑ _ω : Om n 1 M, total S := by
        refine sum_le_sum fun ω _ => ?_
        refine le_trans ?_ (sum_loss_le S (W ∩ lev 1 ω)ᶜ)
        rw [compl_compl, ← filter_mem_eq_inter, sum_filter]
        refine sum_le_sum fun v hv => ?_
        split_ifs with h
        · rw [mul_one]
          exact loss_mono S (fun i hi => by
            rw [mem_compl, mem_filter]; rintro ⟨h1, h2⟩
            rcases mem_union.1 hi with h | h
            · exact (mem_compl.1 h) h1
            · exact (mem_sdiff.1 h).2 h2) v
        · rw [mul_zero]
    _ = _ := by simp

/-! ### Chain rule along an arbitrary order -/

/-- Loss of `u` when everything before `u` is known. -/
noncomputable def ploss (S : Finset (V n)) (ρ : Fin n → ℕ) (u : Fin n) : ℝ := loss S (univ.filter fun w => ρ w < ρ u) u

lemma chain_le (S : Finset (V n)) (ρ : Fin n → ℕ) (inj : Function.Injective ρ) (U : Finset (Fin n)) (B : Finset (Fin n)) :
    (∀ u ∈ B, ∀ w ∈ U, ρ w < ρ u) → bdef S U B ≤ ∑ u ∈ B, ploss S ρ u := by
  classical
  induction B using Finset.induction_on_max_value ρ with
  | empty => intro _; simp [bdef]
  | insert a s ha hm ih =>
    intro h
    have h1 := ih fun u hu => h u (mem_insert_of_mem hu)
    have h2 : loss S (U ∪ s) a ≤ ploss S ρ a := loss_mono S (fun w hw => by
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hw with hw | hw
      · exact h a (mem_insert_self _ _) w hw
      · exact lt_of_le_of_ne (hm w hw) fun e => ha (inj e ▸ hw)) a
    rw [sum_insert ha]; unfold bdef at h1 ⊢; unfold loss at h2
    rw [card_insert_of_notMem ha, union_insert]; push_cast; nlinarith

lemma chain_eq (S : Finset (V n)) (ρ : Fin n → ℕ) (inj : Function.Injective ρ) (B : Finset (Fin n)) :
    (∀ u ∈ B, ∀ w, ρ w < ρ u → w ∈ B) → ∑ u ∈ B, ploss S ρ u = deficit S B := by
  classical
  induction B using Finset.induction_on_max_value ρ with
  | empty => intro _; simp [deficit, G_empty]
  | insert a s ha hm ih =>
    intro h
    have h1 := ih fun u hu w hw => by
      rcases mem_insert.1 (h u (mem_insert_of_mem hu) w hw) with e | e
      · subst e; exact absurd (hm u hu) (by omega)
      · exact e
    have e : univ.filter (fun w => ρ w < ρ a) = s := by
      ext w; simp only [mem_filter, mem_univ, true_and]; constructor
      · intro hw; rcases mem_insert.1 (h a (mem_insert_self _ _) w hw) with e | e
        · subst e; exact absurd hw (lt_irrefl _)
        · exact e
      · exact fun hw => lt_of_le_of_ne (hm w hw) fun e => ha (inj e ▸ hw)
    rw [sum_insert ha, h1]; unfold ploss; rw [e]; unfold loss deficit
    rw [card_insert_of_notMem ha]; push_cast; ring

lemma ploss_total (S : Finset (V n)) (ρ : Fin n → ℕ) (inj : Function.Injective ρ) : ∑ u, ploss S ρ u = total S := by
  rw [chain_eq S ρ inj univ (fun _ _ _ _ => mem_univ _)]; unfold deficit total
  rw [G_univ, card_univ, Fintype.card_fin]; ring

/-- Number of outputs. -/
def outdeg (A : Fin n → Finset (Fin n)) (u : Fin n) : ℕ := (univ.filter fun v => u ∈ A v).card

/-- An order in which neurons with many outputs come first. -/
lemma order_exists (o : Fin n → ℕ) : ∃ ρ : Fin n → ℕ, Function.Injective ρ ∧ ∀ u w, o u < o w → ρ w < ρ u := by
  set N := univ.sup o with hN
  have le : ∀ u, o u ≤ N := fun u => le_sup (f := o) (mem_univ u)
  refine ⟨fun u => (N - o u) * n + u, fun u w h => ?_, fun u w h => ?_⟩
  · have h1 : ((N - o u) * n + u) % n = ((N - o w) * n + w) % n := by simp only at h; rw [h]
    rw [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt u.2, Nat.mod_eq_of_lt w.2] at h1
    exact Fin.ext h1
  · have h1 := le u; have h2 := le w; have := w.2
    have : (N - o w) + 1 ≤ N - o u := by omega
    have := Nat.mul_le_mul_right n this
    show (N - o w) * n + w < (N - o u) * n + u
    rw [add_mul, one_mul] at this; omega

/-- Deficits of the neurons with at most `t` outputs. -/
lemma level_deficit (S : Finset (V n)) (A : Fin n → Finset (Fin n)) (ρ : Fin n → ℕ) (inj : Function.Injective ρ)
    (hρ : ∀ u w, outdeg A u < outdeg A w → ρ w < ρ u) (t : ℕ) :
    ∑ v ∈ univ.filter (fun v => outdeg A v ≤ t), bdef S (univ.filter fun v => outdeg A v ≤ t)ᶜ (A v \ (univ.filter fun v => outdeg A v ≤ t)ᶜ)
      ≤ ∑ u ∈ univ.filter (fun v => outdeg A v ≤ t), outdeg A u * ploss S ρ u := by
  classical
  set W := univ.filter (fun v => outdeg A v ≤ t) with hW
  have l0 : ∀ u, 0 ≤ ploss S ρ u := fun u => loss_nonneg _ _ _
  have e : ∀ v, A v \ Wᶜ = W.filter fun u => u ∈ A v := by
    intro v; ext u; rw [Finset.mem_sdiff, Finset.mem_compl, not_not, Finset.mem_filter (s := W), and_comm]
  calc _ ≤ ∑ v ∈ W, ∑ u ∈ W.filter (fun u => u ∈ A v), ploss S ρ u := by
        refine sum_le_sum fun v _ => ?_
        rw [e v]; refine chain_le S ρ inj _ _ fun u hu w hw => hρ u w ?_
        have h1 := (mem_filter.1 (mem_filter.1 hu).1).2
        have h2 : ¬ outdeg A w ≤ t := fun h => mem_compl.1 hw (mem_filter.2 ⟨mem_univ _, h⟩)
        omega
    _ = ∑ u ∈ W, ∑ v ∈ W, if u ∈ A v then ploss S ρ u else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun v _ => ?_; rw [sum_filter]
    _ ≤ _ := by
        refine sum_le_sum fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (l0 u)
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))

/-! ### Summation over all thresholds -/

lemma tele (m T : ℕ) (hm : 0 < m) (h : m ≤ T) : ∑ t ∈ Ico m T, 1 / ((t:ℝ) * (t + 1)) = 1 / m - 1 / T := by
  induction T, h using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    have : (0:ℝ) < T := by exact_mod_cast lt_of_lt_of_le hm hT
    rw [sum_Ico_succ_top hT, ih]; push_cast; field_simp; ring

lemma tail_small' (δ : ℝ) (δ0 : 0 < δ) : ∃ J : ℕ, ∀ F : Finset ℕ, (∀ j ∈ F, J ≤ j) →
    ∑ j ∈ F, 40 / δ ^ 2 * (1 / (j:ℝ) ^ (1 + δ/2)) ≤ δ := by
  have s : Summable fun j : ℕ => 40 / δ ^ 2 * (1 / (j:ℝ) ^ (1 + δ/2)) :=
    (Real.summable_one_div_nat_rpow.2 (by linarith)).mul_left _
  obtain ⟨s0, hs⟩ := summable_iff_vanishing_norm.1 s δ δ0
  refine ⟨s0.sup id + 1, fun F hF => ?_⟩
  have := hs F (disjoint_left.2 fun j hj hj2 => by
    have h1 := hF j hj; have h2 := le_sup (f := id) hj2; simp only [id] at h2; omega)
  exact (le_abs_self _).trans this.le

/-- The main estimate in natural logarithms. -/
lemma main_est (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1/4) : ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ (n : ℕ) (S : Finset (V n)) (w : Fin n → Fin n → ℝ)
    (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n)), (∀ v, v ∉ A v) → (∀ x ∈ S, ∀ v, x v = true ↔ θ v < fld (w v) (A v) x) →
    (1/2 - δ) * (1 - δ) * S.card * ∑ v, log ((max (outdeg A v) K : ℕ) : ℝ) / ((max (outdeg A v) K : ℕ) : ℝ) ≤ (1 + δ) * total S := by
  classical
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (eventually_num δ δ0 (by linarith))
  obtain ⟨J₀, hJ₀⟩ := tail_small' δ δ0
  have E := ((tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (M₀:ℝ)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 E
  refine ⟨max (max J₀ J₁) 1, fun K hK n S w θ A hA hS => ?_⟩
  have K1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have KJ0 : J₀ ≤ K := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hK
  have KJ1 : J₁ ≤ K := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hK
  obtain ⟨ρ, inj, hρ⟩ := order_exists (outdeg A)
  set o := outdeg A with ho
  set l := ploss S ρ with hl
  have l0 : ∀ u, 0 ≤ l u := fun u => loss_nonneg _ _ _
  have T0 := total_nonneg S
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  set a := (1/2 - δ) * (1 - δ) with ha
  have a0 : 0 ≤ a := mul_nonneg (by linarith) (by linarith)
  -- one threshold
  have level : ∀ t ≥ K, a * log t * S.card * ((univ.filter fun v => o v ≤ t).card : ℝ) ≤
      ∑ u ∈ univ.filter (fun v => o v ≤ t), o u * l u + 40 / δ ^ 2 * (t:ℝ) ^ (1 - δ/2) * total S := by
    intro t ht
    have t1 : (1:ℝ) ≤ t := by exact_mod_cast K1.trans ht
    have tp : (0:ℝ) < t := by linarith
    set y := (t:ℝ) ^ (1 - δ) with hy
    have y1 : 1 ≤ y := one_le_rpow t1 (by linarith)
    set M := ⌈y⌉₊ with hM
    have My : y ≤ M := Nat.le_ceil y
    have My2 : (M:ℝ) ≤ 2 * y := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ y); linarith
    have yt : y ≤ t := by
      calc y ≤ (t:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le t1 (by linarith)
        _ = t := rpow_one _
    have Mt : (M:ℝ) ≤ t := by exact_mod_cast Nat.ceil_le.2 yt
    have Mp : (0:ℝ) < M := by linarith
    have MM : M₀ ≤ M := by
      have h := hJ₁ t (KJ1.trans ht); simp only [Function.comp] at h
      exact_mod_cast h.trans My
    have : NeZero M := ⟨by exact_mod_cast Mp.ne'⟩
    obtain ⟨M8, hΛ, N1, N2⟩ := hM₀ M MM
    have Λ1 : (1 - δ) * log t ≤ log M := by rw [← log_rpow tp]; exact log_le_log (by positivity) My
    have Λ2 : log M ≤ log t := log_le_log Mp Mt
    have Λ0 : 0 ≤ log M := log_nonneg (by linarith)
    set W := univ.filter (fun v => o v ≤ t) with hW
    set C : ℝ := ((Fintype.card (Om n 1 M) : ℕ) : ℝ) with hC
    have Cp : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
    have s := sum_le_sum fun v (_ : v ∈ W) => sharp_vertex_cond S (w v) (θ v) (A v) Wᶜ v (hA v) (fun x hx => hS x hx v) M M8 δ (log M)
      δ0 (by linarith) hΛ N1 N2
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← hC] at s
    have d := level_deficit S A ρ inj hρ t
    have g := loss_avg_cond (M := M) S A hA W
    have g2 := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 10 / δ * log M / C)
    have e : 10 / δ * log M / C * (M * (C * total S)) = 10 / δ * log M * M * total S := by field_simp
    rw [← hC, e] at g2
    have g3 : 10 / δ * log M * M ≤ 40 / δ ^ 2 * (t:ℝ) ^ (1 - δ/2) := by
      have h1 : log t ≤ (t:ℝ) ^ (δ/2) / (δ/2) := log_le_rpow_div tp.le (by linarith)
      calc 10 / δ * log M * M ≤ 10 / δ * ((t:ℝ) ^ (δ/2) / (δ/2)) * (2 * y) := by
            have := Λ2.trans h1; gcongr
        _ = 40 / δ ^ 2 * ((t:ℝ) ^ (δ/2) * y) := by field_simp; ring
        _ = _ := by rw [hy, ← rpow_add tp]; congr 2; ring
    have g4 := mul_le_mul_of_nonneg_right g3 T0
    have h5 : a * log t * S.card * (W.card:ℝ) ≤ (W.card:ℝ) * ((1/2 - δ) * log M * S.card) := by
      have : a * log t ≤ (1/2 - δ) * log M := by
        rw [ha, mul_assoc]; exact mul_le_mul_of_nonneg_left Λ1 (by linarith)
      calc _ ≤ (1/2 - δ) * log M * S.card * (W.card:ℝ) := by gcongr
        _ = _ := by ring
    linarith
  -- weighted sum over the thresholds `K ≤ t < T`
  set m : Fin n → ℕ := fun v => max (o v) K with hm
  have mK : ∀ v, K ≤ m v := fun v => le_max_right _ _
  have mp : ∀ v, 0 < m v := fun v => K1.trans (mK v)
  have fin : ∀ T : ℕ, (∀ v, m v ≤ T) → K ≤ T → a * S.card * ∑ v, log (m v) * (1 / (m v : ℝ) - 1 / T) ≤ (1 + δ) * total S := by
    intro T hT KT
    set c : ℕ → ℝ := fun t => 1 / ((t:ℝ) * (t + 1)) with hc
    have c0 : ∀ t, 0 ≤ c t := fun t => by simp only [hc]; positivity
    have sw : ∀ f : Fin n → ℕ → ℝ, ∑ t ∈ Ico K T, ∑ v ∈ univ.filter (fun v => o v ≤ t), f v t = ∑ v, ∑ t ∈ Ico (m v) T, f v t := by
      intro f; simp only [sum_filter]; rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext t; simp only [mem_filter, mem_Ico, hm]; omega
    have s := sum_le_sum fun t (ht : t ∈ Ico K T) => mul_le_mul_of_nonneg_left (level t (mem_Ico.1 ht).1) (c0 t)
    have L : a * S.card * ∑ v, log (m v) * (1 / (m v : ℝ) - 1 / T) ≤
        ∑ t ∈ Ico K T, c t * (a * log t * S.card * ((univ.filter fun v => o v ≤ t).card : ℝ)) := by
      have e : ∀ t, c t * (a * log t * S.card * ((univ.filter fun v => o v ≤ t).card : ℝ))
          = ∑ v ∈ univ.filter (fun v => o v ≤ t), c t * (a * log t * S.card) := by
        intro t; rw [sum_const, nsmul_eq_mul]; ring
      simp only [e]; rw [sw fun _ t => c t * (a * log t * S.card), mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [← tele (m v) T (mp v) (hT v), mul_sum, mul_sum]
      refine sum_le_sum fun t ht => ?_
      have h1 : log (m v) ≤ log t := log_le_log (by exact_mod_cast mp v) (by exact_mod_cast (mem_Ico.1 ht).1)
      calc a * S.card * (log (m v) * (1 / ((t:ℝ) * (t + 1)))) = c t * (a * log (m v) * S.card) := by simp only [hc]; ring
        _ ≤ _ := by have := c0 t; gcongr
    have R1 : ∑ t ∈ Ico K T, c t * ∑ u ∈ univ.filter (fun v => o v ≤ t), o u * l u ≤ total S := by
      simp only [mul_sum]; rw [sw fun u t => c t * (o u * l u), ← ploss_total S ρ inj]
      refine sum_le_sum fun u _ => ?_
      rw [← sum_mul]; simp only [hc]; rw [tele (m u) T (mp u) (hT u)]
      have mp' : (0:ℝ) < m u := by exact_mod_cast mp u
      have h1 : (1 / (m u : ℝ) - 1 / T) * o u ≤ 1 := by
        have h2 : (o u : ℝ) ≤ m u := by exact_mod_cast le_max_left _ _
        have h3 : (0:ℝ) ≤ 1 / T := by positivity
        have h4 : (0:ℝ) ≤ o u := Nat.cast_nonneg _
        calc _ ≤ 1 / (m u : ℝ) * o u := by gcongr; linarith
          _ ≤ 1 / (m u : ℝ) * m u := by gcongr
          _ = 1 := by field_simp
      calc _ = (1 / (m u : ℝ) - 1 / T) * o u * l u := by ring
        _ ≤ 1 * l u := mul_le_mul_of_nonneg_right h1 (l0 u)
        _ = _ := one_mul _
    have R2 : ∑ t ∈ Ico K T, c t * (40 / δ ^ 2 * (t:ℝ) ^ (1 - δ/2) * total S) ≤ δ * total S := by
      calc _ ≤ ∑ t ∈ Ico K T, 40 / δ ^ 2 * (1 / (t:ℝ) ^ (1 + δ/2)) * total S := by
            refine sum_le_sum fun t ht => ?_
            have tp : (0:ℝ) < t := by exact_mod_cast K1.trans (mem_Ico.1 ht).1
            have h1 : c t * (t:ℝ) ^ (1 - δ/2) ≤ 1 / (t:ℝ) ^ (1 + δ/2) := by
              have e : (t:ℝ) ^ (1 - δ/2) * (t:ℝ) ^ (1 + δ/2) = t * t := by
                rw [← rpow_add tp, show 1 - δ/2 + (1 + δ/2) = ((2:ℕ):ℝ) by push_cast; ring, rpow_natCast]; ring
              have p : 0 < (t:ℝ) ^ (1 + δ/2) := by positivity
              simp only [hc]
              rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) p, e, one_mul]
              gcongr; linarith
            calc _ = 40 / δ ^ 2 * (c t * (t:ℝ) ^ (1 - δ/2)) * total S := by ring
              _ ≤ _ := by gcongr
        _ = (∑ t ∈ Ico K T, 40 / δ ^ 2 * (1 / (t:ℝ) ^ (1 + δ/2))) * total S := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hJ₀ _ fun j hj => KJ0.trans (mem_Ico.1 hj).1) T0
    simp only [mul_add] at s; rw [sum_add_distrib] at s
    linarith
  -- let `T` tend to infinity
  have lim : Tendsto (fun T : ℕ => a * S.card * ∑ v, log (m v) * (1 / (m v : ℝ) - 1 / T)) atTop
      (nhds (a * S.card * ∑ v, log (m v) * (1 / (m v : ℝ) - 0))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun v _ => Tendsto.const_mul _ (Tendsto.const_sub _ ?_))
    exact tendsto_one_div_atTop_nhds_zero_nat
  have := le_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop (max (univ.sup m) K)] with T hT
    exact fin T (fun v => (le_sup (f := m) (mem_univ v)).trans ((le_max_left _ _).trans hT)) ((le_max_right _ _).trans hT))
  simpa only [sub_zero, mul_one_div] using this

lemma field_form (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n)) (x : V n) (hx : IsFixed w θ A x) (v : Fin n) :
    x v = true ↔ (2 * θ v - ∑ u ∈ A v, w v u) < fld (w v) (A v) x := by
  have e : fld (w v) (A v) x = 2 * (∑ u ∈ A v, w v u * (if x u then 1 else 0)) - ∑ u ∈ A v, w v u := by
    unfold fld; rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun u _ => ?_
    unfold sg; split_ifs <;> ring
  rw [hx v, e]; constructor <;> intro <;> linarith

/-- **Bound by out-degrees.** For every `ε > 0` there is `K` such that a network of threshold neurons without self-loops has
at most `2 ^ (n - ∑ v, (1/2 - ε) log₂ (m v) / m v)` fixed points, where `m v` is the larger of `K` and the number of outputs
of `v`. -/
theorem out_degree_bound (ε : ℝ) (e0 : 0 < ε) : ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (A : Fin n → Finset (Fin n)), (∀ v, v ∉ A v) →
    (Nat.card {x : V n // IsFixed w θ A x} : ℝ) ≤
      2 ^ ((n:ℝ) - ∑ v, (1/2 - ε) * logb 2 ((max (outdeg A v) K : ℕ) : ℝ) / ((max (outdeg A v) K : ℕ) : ℝ)) := by
  classical
  set δ := min (ε/3) (1/4) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ ≤ 1/4 := min_le_right _ _
  have δε : 3 * δ ≤ ε := by have := min_le_left (ε/3) (1/4 : ℝ); linarith
  obtain ⟨K₁, hK₁⟩ := main_est δ δ0 δ1
  refine ⟨max K₁ 1, fun K hK n w θ A hA => ?_⟩
  have K1 : 1 ≤ K := (le_max_right _ _).trans hK
  set S : Finset (V n) := univ.filter (IsFixed w θ A) with hSd
  have cS : Nat.card {x : V n // IsFixed w θ A x} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [cS]
  rcases Finset.eq_empty_or_nonempty S with h0 | hne
  · rw [h0]; simp; positivity
  have Np : (0:ℝ) < S.card := by exact_mod_cast hne.card_pos
  have B := hK₁ K ((le_max_left _ _).trans hK) n S w _ A hA fun x hx v => field_form w θ A x (mem_filter.1 hx).2 v
  have T : total S = S.card * (n * log 2 - log S.card) := by unfold total; ring
  set Z := ∑ v, log ((max (outdeg A v) K : ℕ) : ℝ) / ((max (outdeg A v) K : ℕ) : ℝ) with hZ
  have s0 : 0 ≤ Z := sum_nonneg fun v _ => by
    have : (1:ℝ) ≤ ((max (outdeg A v) K : ℕ) : ℝ) := by exact_mod_cast K1.trans (le_max_right _ _)
    exact div_nonneg (log_nonneg this) (by linarith)
  have B2 : (1/2 - δ) * (1 - δ) * Z ≤ (1 + δ) * (n * log 2 - log S.card) := by
    refine le_of_mul_le_mul_left ?_ Np; rw [T] at B; linarith
  have B3 : (1/2 - ε) * Z ≤ n * log 2 - log S.card := by
    have a1 : (1/2 - ε) * (1 + δ) ≤ (1/2 - δ) * (1 - δ) := by nlinarith
    have := (mul_le_mul_of_nonneg_right a1 s0).trans B2
    refine le_of_mul_le_mul_left (a := 1 + δ) ?_ (by linarith); linarith
  have l2p : 0 < log 2 := log_pos one_lt_two
  have e : (S.card : ℝ) = 2 ^ (log S.card / log 2) := by
    rw [rpow_def_of_pos two_pos, mul_div_cancel₀ _ l2p.ne', exp_log Np]
  rw [e]; refine rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [div_le_iff₀ l2p]
  have e2 : ∑ v, (1/2 - ε) * logb 2 ((max (outdeg A v) K : ℕ) : ℝ) / ((max (outdeg A v) K : ℕ) : ℝ) = (1/2 - ε) * Z / log 2 := by
    rw [hZ, mul_sum, sum_div]; refine sum_congr rfl fun v _ => ?_
    unfold logb; ring
  rw [e2, sub_mul, div_mul_cancel₀ _ l2p.ne']; linarith

/-- `log y / y` lies above its tangent at `Y`, for `y, Y ≥ e²`. -/
lemma tangent {y Y : ℝ} (yp : 0 < y) (Yp : 0 < Y) (hy : 2 ≤ log y) (hY : 2 ≤ log Y) :
    log Y / Y - (log Y - 1) / Y ^ 2 * (y - Y) ≤ log y / y := by
  obtain ⟨s, sp, rfl⟩ : ∃ s, 0 < s ∧ y = Y * s := ⟨y / Y, by positivity, by field_simp⟩
  have ls : log (Y * s) = log Y + log s := log_mul Yp.ne' sp.ne'
  rw [ls] at hy ⊢
  have low : 1 - s⁻¹ ≤ log s := one_sub_inv_le_log_of_pos sp
  have low' : s - 1 ≤ s * log s := by
    have := mul_le_mul_of_nonneg_left low sp.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ sp.ne'] at this
  have key : 0 ≤ log Y * (s - 1) ^ 2 + log s - s ^ 2 + s := by
    rcases le_total 1 s with h | h
    · have h1 := mul_le_mul_of_nonneg_right hY (sq_nonneg (s - 1))
      have h2 : 0 ≤ s * (2 * (s-1)^2 + log s - s ^ 2 + s) := by
        have : 0 ≤ (s - 1) ^ 3 := pow_nonneg (by linarith) 3
        nlinarith
      have := nonneg_of_mul_nonneg_right h2 sp
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 - log s ≤ log Y) (sq_nonneg (s - 1))
      have h2 : (2 - s) * (s - 1) ≤ (2 - s) * (s * log s) := mul_le_mul_of_nonneg_left low' (by linarith)
      nlinarith
  have e : (log Y + log s) / (Y * s) - (log Y / Y - (log Y - 1) / Y ^ 2 * (Y * s - Y))
      = (log Y * (s - 1) ^ 2 + log s - s ^ 2 + s) / (Y * s) := by field_simp; ring
  have : 0 ≤ (log Y * (s - 1) ^ 2 + log s - s ^ 2 + s) / (Y * s) := by positivity
  linarith

/-- **Bound by the number of connections.** For every `ε > 0` and all large `d`: a network of `n` threshold neurons without
self-loops and with at most `n d` connections has at most `2 ^ (n (1 - (1/2 - ε) log₂ d / d))` fixed points. -/
theorem average_bound (ε : ℝ) (e0 : 0 < ε) : ∃ d₀ : ℝ, ∀ d ≥ d₀, ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (A : Fin n → Finset (Fin n)), (∀ v, v ∉ A v) → (∑ v, ((A v).card : ℝ) ≤ n * d) →
    (Nat.card {x : V n // IsFixed w θ A x} : ℝ) ≤ 2 ^ ((n:ℝ) * (1 - (1/2 - ε) * logb 2 d / d)) := by
  classical
  set δ := min (ε/2) (1/4) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ ≤ 1/4 := min_le_right _ _
  have δε : 2 * δ ≤ ε := by have := min_le_left (ε/2) (1/4 : ℝ); linarith
  obtain ⟨K₁, hK₁⟩ := out_degree_bound δ δ0
  set K := max K₁ 9 with hK
  have K9 : (9:ℝ) ≤ K := by exact_mod_cast le_max_right _ _
  have l9 : 2 ≤ log (9:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have := exp_one_lt_d9
    calc exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by have := exp_pos 1; gcongr
      _ ≤ 9 := by norm_num
  refine ⟨max 9 (K / δ), fun d hd n w θ A hA hcon => ?_⟩
  have d9 : 9 ≤ d := (le_max_left _ _).trans hd
  have dK : K ≤ δ * d := by have := (le_max_right _ _).trans hd; rwa [div_le_iff₀ δ0, mul_comm] at this
  have dp : 0 < d := by linarith
  refine (hK₁ K (le_max_left _ _) n w θ A hA).trans (rpow_le_rpow_of_exponent_le one_le_two ?_)
  set m : Fin n → ℕ := fun v => max (outdeg A v) K with hm
  have mK : ∀ v, (9:ℝ) ≤ m v := fun v => K9.trans (by exact_mod_cast le_max_right _ _)
  set Y := d + K with hY
  have Yp : 0 < Y := by linarith
  have big : ∀ y : ℝ, 9 ≤ y → 2 ≤ log y := fun y hy => l9.trans (log_le_log (by norm_num) hy)
  have LY := big Y (by linarith)
  have sm : ∑ v, (m v : ℝ) ≤ n * Y := by
    have h1 : ∀ v, (m v : ℝ) ≤ outdeg A v + K := fun v => by exact_mod_cast max_le (by omega) (by omega)
    have h2 : ∑ v, (outdeg A v : ℝ) = ∑ v, ((A v).card : ℝ) := by
      have a1 : ∀ u, (outdeg A u : ℝ) = ∑ v, if u ∈ A v then (1:ℝ) else 0 := fun u => by unfold outdeg; rw [sum_boole]
      have a2 : ∀ v, ((A v).card : ℝ) = ∑ u, if u ∈ A v then (1:ℝ) else 0 := fun v => by rw [sum_boole]; simp
      simp only [a1, a2]; exact sum_comm
    have h3 := sum_le_sum fun v (_ : v ∈ univ) => h1 v
    rw [sum_add_distrib, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [hY, mul_add]; linarith
  have jen : n * (log Y / Y) ≤ ∑ v, log (m v) / (m v : ℝ) := by
    have h := sum_le_sum fun v (_ : v ∈ univ) => tangent (by linarith [mK v]) Yp (big _ (mK v)) LY
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
    have q : 0 ≤ (log Y - 1) / Y ^ 2 := div_nonneg (by linarith) (by positivity)
    have := mul_nonpos_of_nonneg_of_nonpos q (by linarith : ∑ v, (m v : ℝ) - n * Y ≤ 0)
    linarith
  have ld : 0 < log d := log_pos (by linarith)
  have comp : (1 - δ) * (log d / d) ≤ log Y / Y := by
    have h1 : log d ≤ log Y := log_le_log dp (by rw [hY]; linarith)
    rw [mul_div_assoc', div_le_div_iff₀ dp Yp]
    have h2 : (1 - δ) * Y ≤ d := by rw [hY]; nlinarith
    calc (1 - δ) * log d * Y = log d * ((1 - δ) * Y) := by ring
      _ ≤ log Y * d := mul_le_mul h1 h2 (mul_nonneg (by linarith) Yp.le) (by linarith)
  have l2p : 0 < log 2 := log_pos one_lt_two
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have e2 : ∑ v, (1/2 - δ) * logb 2 (m v : ℝ) / (m v : ℝ) = (1/2 - δ) / log 2 * ∑ v, log (m v) / (m v : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
    unfold logb; ring
  show (n:ℝ) - ∑ v, (1/2 - δ) * logb 2 (m v : ℝ) / (m v : ℝ) ≤ _
  rw [e2]
  have p : 0 ≤ (1/2 - δ) / log 2 := div_nonneg (by linarith) l2p.le
  have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left comp n0).trans jen) p
  have h2 : (n:ℝ) * ((1/2 - ε) * logb 2 d / d) ≤ (1/2 - δ) / log 2 * (n * ((1 - δ) * (log d / d))) := by
    have a1 : 1/2 - ε ≤ (1/2 - δ) * (1 - δ) := by nlinarith
    have a2 : 0 ≤ n * (log d / log 2 / d) := by positivity
    have := mul_le_mul_of_nonneg_right a1 a2
    calc _ = (1/2 - ε) * (n * (log d / log 2 / d)) := by unfold logb; ring
      _ ≤ _ := this
      _ = _ := by ring
  linarith

end Sparse
