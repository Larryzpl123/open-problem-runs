import Ctln.TriVal
open scoped Matrix
open Finset

namespace CTLN
namespace Tri

/-- the pair (T_k, U_k): `T_m` is the matching polynomial of the chain of `m` triangles, in `x = 1/l` -/
def TU (x : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1 + x, 1)
  | k+1 => ((1 + x^2) * (TU x k).1 + 2 * x^2 * (TU x k).2, (TU x k).1 + x^2 * (TU x k).2)

def eps (x : ℂ) (e : ℕ) : ℂ := if e % 3 = 2 then (TU x (e/3)).1 else (TU x (e/3)).2

lemma S_range {h : ℕ} (g : ℕ → ℂ) (r : ℕ) (hr : r ≤ h) :
    S (fun e : Fin h => g e) r = ∑ i ∈ range r, g i := by
  induction r with
  | zero => simp [S]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), S, S]
    have : ∀ e : Fin h, wt ((e:ℕ) < r+1) (g e) = wt ((e:ℕ) < r) (g e) + wt (e = ⟨r, hr⟩ ∧ True) (g e) := by
      intro e
      by_cases h1 : (e:ℕ) < r
      · have h3 : e ≠ ⟨r, hr⟩ := by rintro rfl; simp at h1
        simp [h1, h3, Nat.lt_succ_of_lt h1]
      · by_cases h2 : (e:ℕ) = r
        · have : e = ⟨r, hr⟩ := Fin.ext h2
          simp [this]
        · have h3 : e ≠ ⟨r, hr⟩ := by rintro rfl; simp at h2
          have h4 : ¬ (e:ℕ) < r+1 := by omega
          simp [h1, h3, h4]
    simp only [this, Finset.sum_add_distrib, sum_one]
    simp

lemma eps_sum (x : ℂ) (k : ℕ) : 1 + x * (1 + x * ∑ i ∈ range (3*k), eps x i) = (TU x k).1 := by
  induction k with
  | zero => simp [TU]
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have e0 : eps x (3*k) = (TU x k).2 := by
      simp only [eps]; rw [if_neg (by omega), show 3*k/3 = k by omega]
    have e1 : eps x (3*k+1) = (TU x k).2 := by
      simp only [eps]; rw [if_neg (by omega), show (3*k+1)/3 = k by omega]
    have e2 : eps x (3*k+1+1) = (TU x k).1 := by
      simp only [eps]; rw [if_pos (by omega), show (3*k+1+1)/3 = k by omega]
    rw [e0, e1, e2]; simp only [TU]; linear_combination ih

lemma eps_sum' (x : ℂ) (k : ℕ) : 1 + x * (1 + x * ∑ i ∈ range (3*k+1), eps x i) = (TU x (k+1)).2 := by
  rw [Finset.sum_range_succ]
  have e0 : eps x (3*k) = (TU x k).2 := by
    simp only [eps]; rw [if_neg (by omega), show 3*k/3 = k by omega]
  rw [e0]; simp only [TU]; linear_combination eps_sum x k

def RR (m : ℕ) (j : Fin (2*m)) : ℕ := if (j:ℕ) = 2*m-1 then 3*m else if (j:ℕ) % 2 = 0 then 3*((j:ℕ)/2) else 3*((j:ℕ)/2)+1

def io (m : ℕ) (e : Fin (3*m)) : Fin (2*m) :=
  ⟨if (e:ℕ) % 3 = 2 then 2*((e:ℕ)/3) else 2*((e:ℕ)/3)-1, by have := e.2; split_ifs <;> omega⟩

lemma RR_le (m : ℕ) (j) : RR m j ≤ 3*m := by
  have := j.2; unfold RR; split_ifs <;> omega

lemma RR_io (m : ℕ) (e : Fin (3*m)) :
    RR m (io m e) = if (e:ℕ) % 3 = 2 then 3*((e:ℕ)/3) else 3*((e:ℕ)/3) - 2 := by
  have := e.2
  unfold RR io; simp only; split_ifs <;> omega

lemma E_rec (m : ℕ) (x : ℂ) (e : Fin (3*m)) :
    eps x e = 1 + wt (2 ≤ (e:ℕ)) (x * (1 + x * S (fun e : Fin (3*m) => eps x e) (RR m (io m e)))) := by
  rw [S_range (eps x) _ (RR_le _ _), RR_io]
  have he := e.2
  by_cases h2 : (e:ℕ) % 3 = 2
  · rw [wt_pos (by omega), if_pos h2, eps_sum, eps, if_pos h2]
  · by_cases h1 : 2 ≤ (e:ℕ)
    · rw [wt_pos h1, if_neg h2, eps, if_neg h2]
      obtain ⟨k, hk⟩ : ∃ k, (e:ℕ)/3 = k+1 := ⟨(e:ℕ)/3 - 1, by omega⟩
      rw [hk, show 3*(k+1)-2 = 3*k+1 by omega, eps_sum']
    · rw [wt_neg h1, eps, if_neg h2, show (e:ℕ)/3 = 0 by omega]; simp [TU]

lemma noBad_reindex' {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (φ : W ≃ V) (N : Matrix V V ℝ) (c : ℝ)
    (h : NoBad N c) : NoBad (N.submatrix φ φ) c := by
  intro l u μ hl hu hN hsum
  refine h l (u ∘ φ.symm) μ hl ?_ ?_ ?_
  · intro h0; apply hu; funext i
    have := congrFun h0 (φ i); simpa using this
  · intro i
    have := hN (φ.symm i)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    rw [← φ.sum_comp]; simpa using this
  · rw [← hsum, ← φ.sum_comp]; simp

/-- The network of the triangle chain, on every number of vertices `n ≥ 30m²+9m`. -/
theorem tri_net (m n : ℕ) (hm : 1 ≤ m) (hn : 30*m^2 + 9*m ≤ n) (c : ℝ) (hc : 2 < c)
    (hz : ∀ l : ℂ, l.re ≤ -1/c → (TU l⁻¹ m).1 ≠ 0) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, (∀ i j, N i j = 0 ∨ N i j = 1) ∧ (∀ i, N i i = 0) ∧ (∃ i j, i ≠ j ∧ N i j = 1) ∧
      Good N (c - 1) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, n = 30*m^2 + 9*m + K := ⟨n - (30*m^2+9*m), by omega⟩
  set top : Fin (2*m) := ⟨2*m-1, by omega⟩ with htopdef
  have htop : RR m top = 3*m := by simp [RR, htopdef]
  let A := St (3*m) (Fin (2*m)) K
  let c1 : A → A → Prop := ch (RR m) (io m) top (fun e => 2 ≤ (e:ℕ))
  let r1 : A → Prop := rt top
  let p := 2*(3*m)
  have hp : 0 < p := by omega
  let N0 := rowN p c1 r1
  have hio : ∀ e : Fin (3*m), RR m (io m e) ≤ e := by
    intro e; rw [RR_io]; split_ifs <;> omega
  have hrk : ∀ a b, c1 a b → rkk (RR m) b < rkk (RR m) a := rkk_lt (RR_le m) hio
  have hdeg : ∀ a, #{b | c1 a b} ≤ p := fun a => deg_le (RR_le m) a
  have hrt : #{b | r1 b} = p := rt_card
  have hNB : NoBad N0 c := by
    refine rowN_noBad p c1 r1 hp (rkk (RR m)) hrk hdeg hrt c (by linarith) fun l hl => ?_
    set x := l⁻¹ with hx
    have hF : (TU x m).1 = 1 + x * (1 + x * S (fun e : Fin (3*m) => eps x e) (3*m)) := by
      rw [S_range (eps x) _ le_rfl, eps_sum]
    refine ⟨val (RR m) x (TU x m).1 (fun e => eps x e), fun a => ?_, ?_⟩
    · have := val_rec (ι := io m) (φ := fun e => 2 ≤ (e:ℕ)) hF htop
        (fun e he => by rw [RR_io]; have : ¬ 2 ≤ (e:ℕ) := he; split_ifs <;> omega) (E_rec m x) (RR_le m) a
      simp only [wt_eq]; exact this
    · have := val_rt (K := K) (by omega : 0 < 3*m) hF htop
      simp only [wt_eq]
      rw [this]; exact pow_ne_zero _ (hz l hl)
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin p ⊕ A) := by
    simp only [A, St, p, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    rw [hK]; ring
  let ψ : Fin n ≃ Fin p ⊕ A := Fintype.equivOfCardEq hcard
  have hm3 : 0 < 3*m := by omega
  have hone : N0 (.inl ⟨0, hp⟩) (.inr (Yy ⟨0, hm3⟩)) = 1 := by
    show (if r1 (Yy ⟨0, hm3⟩) then (1:ℝ) else 0) = 1
    rw [if_pos]; exact trivial
  haveI : Nonempty (Fin n) := ⟨ψ.symm (.inl ⟨0, hp⟩)⟩
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < 1 + c * p := by positivity
  refine ⟨N0.submatrix ψ ψ, fun i j => rowN_01 _ _ _ _ _, fun i => rowN_diag _ _ _ _ hrk _,
    ⟨ψ.symm (.inl ⟨0, hp⟩), ψ.symm (.inr (Yy ⟨0, hm3⟩)), fun e => by simpa using ψ.symm.injective e, by simpa using hone⟩, ?_⟩
  refine reduction _ _ hc (fun _ => 1/(1 + c*p)) (fun _ => by positivity) ?_ (noBad_reindex' ψ N0 _ hNB)
  intro i
  have := rowN_sum p c1 r1 hdeg hrt (ψ i)
  have h2 : (N0.submatrix ψ ψ *ᵥ fun _ => 1/(1 + c*p)) i = p * (1/(1+c*p)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← Finset.sum_mul, ψ.sum_comp (fun j => N0 (ψ i) j), this]
  rw [h2]; field_simp

end Tri
end CTLN
