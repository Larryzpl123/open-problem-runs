import Ctln.ConstRow
open Finset

namespace CTLN
namespace Tri

/-- Vertices: `Al (a,e)`, `Ah (a,e)` (low or high copy `a`, first edge `e`, no monomer),
`Xl (a,j)`, `Xh (a,j)`, `Y a` (states with a monomer), and `K` isolated vertices. -/
abbrev St (h : ℕ) (J : Type) (K : ℕ) :=
  (Fin h × Fin h) ⊕ (Fin h × Fin h) ⊕ (Fin h × J) ⊕ (Fin h × J) ⊕ Fin h ⊕ Fin K

section
variable {h : ℕ} {J : Type} {K : ℕ}
@[match_pattern] abbrev Al (a e : Fin h) : St h J K := .inl (a, e)
@[match_pattern] abbrev Ah (a e : Fin h) : St h J K := .inr (.inl (a, e))
@[match_pattern] abbrev Xl (a : Fin h) (j : J) : St h J K := .inr (.inr (.inl (a, j)))
@[match_pattern] abbrev Xh (a : Fin h) (j : J) : St h J K := .inr (.inr (.inr (.inl (a, j))))
@[match_pattern] abbrev Yy (a : Fin h) : St h J K := .inr (.inr (.inr (.inr (.inl a))))
@[match_pattern] abbrev Pd (k : Fin K) : St h J K := .inr (.inr (.inr (.inr (.inr k))))

variable (R : J → ℕ) (ι : Fin h → J) (top : J) (φ : Fin h → Prop)

def ch : St h J K → St h J K → Prop
  | Al a e, Xl b j => ((a < b ∧ (b:ℕ)+1 < h) ∧ j = top) ∨ ((b = a ∧ φ e) ∧ j = ι e)
  | Al a e, Xh b j => ((a < b ∧ ¬ (b:ℕ)+1 < h) ∨ (b < a ∨ (b = a ∧ R (ι e) ≤ a+1))) ∧ j = top
  | Al a e, Yy b => a < b ∨ (b = a ∧ (a:ℕ)+1 < R (ι e))
  | Ah a e, Xh b j => (b < a ∧ j = top) ∨ ((b = a ∧ φ e) ∧ j = ι e)
  | Xl a j, Al b e => b = a ∧ ((e:ℕ) < R j ∧ (R j ≤ a+1 ∨ (a:ℕ)+1 ≤ e))
  | Xl a j, Ah b _ => b = a ∧ (a:ℕ)+1 < R j
  | Xl a j, Xl b i => (R j ≤ a+1 ∧ (a < b ∧ (b:ℕ)+1 < h)) ∧ i = top
  | Xl a j, Xh b i => ((R j ≤ a+1 ∧ (a < b ∧ ¬ (b:ℕ)+1 < h)) ∨ (b < a ∨ (b = a ∧ R j ≤ a+1))) ∧ i = top
  | Xl a j, Yy b => R j ≤ a+1 ∧ a < b
  | Xh a j, Ah b e => b = a ∧ (e:ℕ) < R j
  | Xh a _, Xh b i => b < a ∧ i = top
  | Yy a, Al b e => b = a ∧ (e:ℕ) < a+1
  | Yy a, Xl b i => (a < b ∧ (b:ℕ)+1 < h) ∧ i = top
  | Yy a, Xh b i => ((a < b ∧ ¬ (b:ℕ)+1 < h) ∨ (b < a ∨ b = a)) ∧ i = top
  | Yy a, Yy b => a < b
  | _, _ => False

def rt : St h J K → Prop
  | Xl b j => (b:ℕ)+1 < h ∧ j = top
  | Xh b j => ¬ (b:ℕ)+1 < h ∧ j = top
  | Yy _ => True
  | _ => False

/-- rank: strictly decreasing along arcs -/
def rkk : St h J K → ℕ
  | Al a e => (2*h - a) * (2*h+1) + (2*e+1)
  | Ah a e => (a+1) * (2*h+1) + (2*e+1)
  | Xl a j => (2*h - a) * (2*h+1) + 2 * R j
  | Xh a j => (a+1) * (2*h+1) + 2 * R j
  | Yy a => (2*h - a) * (2*h+1) + 2 * (a+1)
  | Pd _ => 0

lemma rk_aux {H p q u v : ℕ} (h1 : p < q) (h2 : u ≤ 2*H) : p * (2*H+1) + u < q * (2*H+1) + v := by
  have : (p+1) * (2*H+1) ≤ q * (2*H+1) := Nat.mul_le_mul_right _ h1
  nlinarith

variable {R ι top φ}

lemma rkk_lt (hRh : ∀ j, R j ≤ h) (hι : ∀ e, R (ι e) ≤ e) (v w : St h J K)
    (hvw : ch R ι top φ v w) : rkk R w < rkk R v := by
  rcases v with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a | a <;>
  rcases w with ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨b, i⟩ | ⟨b, i⟩ | b | b <;>
  simp only [ch] at hvw <;> simp only [rkk]
  all_goals first
    | exact hvw.elim
    | skip
  all_goals have ha := a.2
  all_goals have hb := b.2
  all_goals try simp only [Fin.lt_def] at hvw
  · rcases hvw with ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨rfl, h2⟩, rfl⟩
    · exact rk_aux (by omega) (by have := hRh i; omega)
    · have := hι e; omega
  · obtain ⟨h1, rfl⟩ := hvw
    exact rk_aux (by omega) (by have := hRh i; omega)
  · rcases hvw with h1 | ⟨rfl, h2⟩
    · exact rk_aux (by omega) (by omega)
    · have := hι e; omega
  · rcases hvw with ⟨h1, rfl⟩ | ⟨⟨rfl, h2⟩, rfl⟩
    · exact rk_aux (by omega) (by have := hRh i; omega)
    · have := hι e; omega
  · obtain ⟨rfl, h1⟩ := hvw; omega
  · obtain ⟨rfl, h1⟩ := hvw; have := e'.2; exact rk_aux (by omega) (by omega)
  · obtain ⟨⟨h1, h2⟩, rfl⟩ := hvw; exact rk_aux (by omega) (by have := hRh i; omega)
  · obtain ⟨h1, rfl⟩ := hvw; exact rk_aux (by omega) (by have := hRh i; omega)
  · exact rk_aux (by omega) (by omega)
  · obtain ⟨rfl, h1⟩ := hvw; omega
  · obtain ⟨h1, rfl⟩ := hvw; exact rk_aux (by omega) (by have := hRh i; omega)
  · obtain ⟨rfl, h1⟩ := hvw; omega
  · obtain ⟨⟨h1, h2⟩, rfl⟩ := hvw; exact rk_aux (by omega) (by have := hRh i; omega)
  · obtain ⟨h1, rfl⟩ := hvw; exact rk_aux (by omega) (by have := hRh i; omega)
  · exact rk_aux (by omega) (by omega)

/-- numbering of the children of a vertex, used to bound the out-degree -/
def idx (R : J → ℕ) (ι : Fin h → J) : St h J K → St h J K → ℕ
  | Al a e, Xl b _ => if b = a ∧ R (ι e) ≤ a+1 then a else 2*h-1-b
  | Xl a j, Al _ e => if R j ≤ a+1 then e else h + (e-a-1)
  | _, Al _ e => e
  | _, Ah _ e => e
  | _, Xl b _ => 2*h-1-b
  | _, Xh b _ => 2*h-1-b
  | _, Yy b => b
  | _, Pd _ => 0

open Classical in
lemma deg_le [Fintype J] (hRh : ∀ j, R j ≤ h) (v : St h J K) :
    #{w | ch R ι top φ v w} ≤ 2*h := by
  rw [← Finset.card_range (2*h)]
  refine Finset.card_le_card_of_injOn (idx R ι v) ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp only [Finset.coe_range, Set.mem_Iio]
    rcases v with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a | a <;>
    rcases w with ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨b, i⟩ | ⟨b, i⟩ | b | b <;>
    simp only [ch] at hw <;> simp only [idx] <;> (try split_ifs) <;> omega
  · intro w hw w' hw' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
    rcases v with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a | a <;>
    rcases w with ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨b, i⟩ | ⟨b, i⟩ | b | b <;>
    simp only [ch] at hw <;>
    rcases w' with ⟨b', e''⟩ | ⟨b', e''⟩ | ⟨b', i'⟩ | ⟨b', i'⟩ | b' | b' <;>
    simp only [ch] at hw' <;> simp only [idx] at heq <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff] at * <;>
    (try simp only [Fin.lt_def] at hw hw') <;>
    first
      | omega
      | (split_ifs at heq <;> omega)
      | (refine ⟨by omega, ?_⟩; omega)
      | (refine ⟨by omega, ?_⟩; exact hw.2.trans hw'.2.symm)
      | (rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hw' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
          (try split_ifs at heq) <;> first | (exfalso; omega) | exact ⟨by omega, rfl⟩)

/-- `z` if `P` holds, else `0` -/
noncomputable def wt (P : Prop) (z : ℂ) : ℂ := @ite ℂ P (Classical.propDecidable P) z 0

lemma wt_eq (P : Prop) [Decidable P] (z : ℂ) : (if P then z else 0) = wt P z := by
  unfold wt; split_ifs <;> rfl
lemma wt_pos {P : Prop} (h : P) (z : ℂ) : wt P z = z := by simp [wt, h]
lemma wt_neg {P : Prop} (h : ¬ P) (z : ℂ) : wt P z = 0 := by simp [wt, h]
@[simp] lemma wt_true (z : ℂ) : wt True z = z := wt_pos trivial z
@[simp] lemma wt_false (z : ℂ) : wt False z = 0 := wt_neg id z

lemma sum_or {β : Type} [Fintype β] (P Q : β → Prop) (f : β → ℂ) (hd : ∀ b, P b → ¬ Q b) :
    ∑ b, wt (P b ∨ Q b) (f b) = ∑ b, wt (P b) (f b) + ∑ b, wt (Q b) (f b) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : P b
  · simp [h1, hd b h1]
  · simp [h1]

lemma sum_snd {β γ : Type} [Fintype β] [Fintype γ] (P : β → Prop) (t : γ) (f : β × γ → ℂ) :
    ∑ x : β × γ, wt (P x.1 ∧ x.2 = t) (f x) = ∑ b, wt (P b) (f (b, t)) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single t]
  · simp
  · intro c _ hc; simp [hc]
  · simp

lemma sum_fst {β γ : Type} [Fintype β] [Fintype γ] (Q : γ → Prop) (a : β) (f : β × γ → ℂ) :
    ∑ x : β × γ, wt (x.1 = a ∧ Q x.2) (f x) = ∑ c, wt (Q c) (f (a, c)) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma sum_one {β : Type} [Fintype β] (P : Prop) (a : β) (f : β → ℂ) :
    ∑ b, wt (b = a ∧ P) (f b) = wt P (f a) := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
lemma rt_card [Fintype J] : #{w : St h J K | rt top w} = 2*h := by
  have : ((#{w : St h J K | rt top w} : ℕ) : ℂ) = ((2*h : ℕ) : ℂ) := by
    rw [Finset.card_filter]; push_cast
    simp only [wt_eq]
    simp only [Fintype.sum_sum_type, rt]
    rw [sum_snd (fun b : Fin h => (b:ℕ)+1 < h) top (fun _ => (1:ℂ)),
      sum_snd (fun b : Fin h => ¬ (b:ℕ)+1 < h) top (fun _ => (1:ℂ))]
    simp only [wt_false, Finset.sum_const_zero, zero_add, wt_true, add_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    have : ∀ b : Fin h, (wt ((b:ℕ)+1 < h) 1 + wt (¬ (b:ℕ)+1 < h) 1) = 1 := by
      intro b; by_cases h : (b:ℕ)+1 < h <;> simp [h]
    simp only [this]; simp; ring
  exact_mod_cast this
end
end Tri
end CTLN
