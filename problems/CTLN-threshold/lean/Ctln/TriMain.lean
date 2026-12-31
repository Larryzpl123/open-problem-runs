import Ctln.TriZero
import Ctln.Bounded
import Target
open scoped Matrix

namespace CTLN

/-- Some nondegenerate non-clique CTLN on `n` neurons has, at the ratio `q > 1`, a linearly stable fixed point with
full support. `N` is the non-edge matrix, `A = I - W`. -/
def HasWitness (n : ℕ) (q : ℝ) : Prop :=
  1 < q ∧
    ∃ N : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, N i j = 0 ∨ N i j = 1) ∧ (∀ i, N i i = 0) ∧ (∃ i j, i ≠ j ∧ N i j = 1) ∧
      ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ ε < δ / (1 + δ) ∧ δ * (1 - ε) / ε = q ∧
        let A : Matrix (Fin n) (Fin n) ℝ :=
          ε • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N
        (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 1) ∧
        (∀ z : ℂ, z.re ≤ 0 → (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal).det ≠ 0) ∧
        (∀ s : Finset (Fin n), s.Nonempty →
          let B : Matrix ↥s ↥s ℝ := A.submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)
          B.det ≠ 0 ∧ ∀ j : ↥s, (B.updateCol j (fun _ => 1)).det ≠ 0)

open Classical in
/-- `q*(n)`: the supremum of these ratios, and `1` if there are none. -/
noncomputable def qstar (n : ℕ) : ℝ :=
  if {q | HasWitness n q}.Nonempty then sSup {q | HasWitness n q} else 1

lemma bddAbove_witness (n : ℕ) : BddAbove {q | HasWitness n q} := by
  refine ⟨2 * (n:ℝ)^2, ?_⟩
  rintro q ⟨_, N, h01, hd, hne, ε, δ, he, he1, hδ, _, hq, _, hst, _⟩
  have := ratio_le N h01 hd hne ε δ he he1 hδ hst
  rw [Fintype.card_fin, hq] at this; exact this

lemma le_qstar {n : ℕ} {q : ℝ} (h : HasWitness n q) : q ≤ qstar n := by
  rw [qstar, if_pos ⟨q, h⟩]; exact le_csSup (bddAbove_witness n) h

lemma one_le_qstar (n : ℕ) : 1 ≤ qstar n := by
  by_cases h : {q | HasWitness n q}.Nonempty
  · obtain ⟨q, hq⟩ := h; exact hq.1.le.trans (le_qstar hq)
  · rw [qstar, if_neg h]

/-- `q*(n) ≥ (2m+1)/1.468 - 1` for `m ≥ 1` and `n ≥ 30m² + 9m`. -/
theorem qstar_step (m n : ℕ) (hm : 1 ≤ m) (hn : 30*m^2 + 9*m ≤ n) : (2*m+1)/1.468 - 1 ≤ qstar n := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : (2:ℝ) < (2*m+1)/1.468 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  obtain ⟨N, h01, hd, hne, ε, δ, he, he1, hδ, hleg, hq, hx, hst, hdet⟩ :=
    Tri.tri_net m n hm hn ((2*m+1)/1.468) hc fun l hl => Tri.tri_zero m hm l (by
      refine hl.trans (le_of_eq ?_)
      have : (2*(m:ℝ)+1) ≠ 0 := by positivity
      field_simp; norm_num)
  exact le_qstar ⟨by linarith, N, h01, hd, hne, ε, δ, he, he1, hδ, hleg, hq, hx, hst, hdet⟩

/-- The lower bound for every number `n` of neurons. -/
theorem qstar_lower (n : ℕ) : 0.248 * Real.sqrt n - 1.9 < qstar n := by
  by_cases hn : n < 39
  · have h1 : Real.sqrt n ≤ 7 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n:ℝ) < 39 := by exact_mod_cast hn
      linarith
    have := one_le_qstar n
    linarith
  · push Not at hn
    set m := Nat.findGreatest (fun m => 30*m^2 + 9*m ≤ n) n with hmdef
    have h1 : 1 ≤ m := Nat.le_findGreatest (by omega) (by omega)
    have h2 : 30*m^2 + 9*m ≤ n := Nat.findGreatest_spec (P := fun m => 30*m^2 + 9*m ≤ n) (m := 1) (by omega) (by omega)
    have h3 : n < 30*(m+1)^2 + 9*(m+1) := by
      by_contra h; push Not at h
      have : m + 1 ≤ m := Nat.le_findGreatest (by nlinarith) h
      omega
    have h4 : (n:ℝ) < 30*((m:ℝ)+1)^2 + 9*(m+1) := by exact_mod_cast h3
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h5 : Real.sqrt n ≤ 5.4773 * (m + 1.15) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h6 := qstar_step m n h1 h2
    have h7 : 1.3623*(m:ℝ) + 0.6811 ≤ (2*m+1)/1.468 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith

/-- The question registered by Lean4Human, with a much better constant than in `Solution.lean`. This also shows
that `qstar` is the quantity in that statement. -/
theorem target_from_qstar : wishpool_target_prop := by
  refine ⟨0.1, by norm_num, 169, fun n hn => ?_⟩
  have h1 : (13:ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
    have : (169:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 := qstar_lower n
  have h3 : 0.1 * Real.sqrt n ≤ qstar n := by linarith
  exact h3

end CTLN
