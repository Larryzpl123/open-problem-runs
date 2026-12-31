import Ctln.NGraph
import Ctln.NAlg
import Ctln.Ring
import Ctln.Red2
/-! Stability of the network of the n / log n bound. -/
namespace CTLN.NGraph
open Finset CTLN.NSum

variable {k e ℓ H : ℕ}

open Classical in
/-- the non-edge matrix -/
noncomputable def NN (k e ℓ : ℕ) : Matrix (V k e) (V k e) ℝ := fun a b => if arc ℓ a b then 1 else 0

lemma NN_row {ℓ : ℕ} (u : V k e → ℂ) (a : V k e) : ∑ b, ((NN k e ℓ a b : ℝ) : ℂ) * u b = rs ℓ u a := by
  classical
  refine sum_congr rfl fun b _ => ?_
  rw [wt_eq, NN]; split_ifs <;> simp

/-- a solution with `z ≠ 0` whose ring part is constant is constant on classes -/
lemma ring_eq (hℓ : 2 ≤ ℓ) (hH : 2^(k+1) = ℓ * H) {z μ : ℂ} {u : V k e → ℂ} (hz : z ≠ 0)
    (h : ∀ a, rs ℓ u a = z * u a + μ) :
    ∃ p r C : ℂ, (∀ q, u (.inr (.inr (.inr (.inl q)))) = p) ∧ (∀ q, u (.inr (.inr (.inr (.inr q)))) = r) ∧
      ∀ x : ZMod (2^(k+1)), z^2 * u (.inl x) + 2 * (2 * u (.inl x) + u (.inl (x+1)) + u (.inl (x-1)))
        = C - z * (if ℓ ∣ x.val then u (.inl x) - u (.inl (x+1)) else 0) := by
  have hp : ∀ q, u (.inr (.inr (.inr (.inl q)))) = u (.inr (.inr (.inr (.inl 0)))) := fun q => by
    have h1 := h (.inr (.inr (.inr (.inl q)))); have h2 := h (.inr (.inr (.inr (.inl 0))))
    rw [rs_p] at h1 h2
    apply mul_left_cancel₀ hz; linear_combination h2 - h1
  have hr : ∀ q, u (.inr (.inr (.inr (.inr q)))) = u (.inr (.inr (.inr (.inr 0)))) := fun q => by
    have h1 := h (.inr (.inr (.inr (.inr q)))); have h2 := h (.inr (.inr (.inr (.inr 0))))
    rw [rs_r] at h1 h2
    apply mul_left_cancel₀ hz; linear_combination h2 - h1
  generalize u (.inr (.inr (.inr (.inl 0)))) = p at hp
  generalize u (.inr (.inr (.inr (.inr 0)))) = r at hr
  set g : ZMod (2^(k+1)) → ℂ := fun x => u (.inl x) with hg
  have hb : ∀ (c : Fin 2 × Fin 2) (i : Fin k) (j : Fin (2^(k-i))), z * u (.inr (.inl (c, ⟨i, j⟩)))
      = (∑ y : ZMod (2^(k+1)), if bl c.1 y i = j then g y else 0) + (8*r - μ) := fun c i j => by
    have h1 := h (.inr (.inl (c, ⟨i, j⟩)))
    rw [rs_b] at h1; simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1; linear_combination -h1
  refine ⟨p, r, z * (∑ y : ZMod (2^(k+1)), if ℓ ∣ y.val then g y else 0) + 4 * (∑ y, g y) + 4 * k * (8*r-μ) + 2*z*p - z*μ,
    hp, hr, fun x => ?_⟩
  have h1 := h (.inl x)
  rw [rs_v hℓ ⟨H, hH⟩] at h1
  simp only [hp] at h1
  rw [sum_fin_lt (by norm_num)] at h1
  have h2 := blk_ring g (8*r-μ) x
  have h3 : z * (∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)),
          if ((j:ℕ) ≠ bl c.1 x i ∧ (j:ℕ)/2 = bl c.1 x i / 2) then u (.inr (.inl (c, ⟨i, j⟩))) else 0)
      = ∑ c : Fin 2 × Fin 2, ∑ i : Fin k, ∑ j : Fin (2^(k-i)), if ((j:ℕ) ≠ bl c.1 x i ∧ (j:ℕ)/2 = bl c.1 x i / 2) then
        (∑ y : ZMod (2^(k+1)), if bl c.1 y i = j then g y else 0) + (8*r-μ) else 0 := by
    simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hb]; split_ifs <;> simp
  rw [h2] at h3
  push_cast at h1
  simp only [hg] at h1 h3 ⊢
  linear_combination h3 - z * h1

lemma const_cls (hk : 0 < k) {z μ V0 p r : ℂ} {u : V k e → ℂ} (hz : z ≠ 0)
    (h : ∀ a, rs ℓ u a = z * u a + μ) (hv : ∀ x, u (.inl x) = V0)
    (hp : ∀ q, u (.inr (.inr (.inr (.inl q)))) = p) (hr : ∀ q, u (.inr (.inr (.inr (.inr q)))) = r) :
    u = cls V0 ((8*r-μ)/z) (2*V0/z) p r := by
  funext a
  rcases a with x | b | q | q | q
  · exact hv x
  · have h1 := h (.inr (.inl b))
    rw [rs_b] at h1; simp only [hr, hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [bl_card] at h1
    simp only [cls]; field_simp; push_cast at h1; linear_combination -h1
  · have h1 := h (.inr (.inr (.inl q)))
    rw [rs_e] at h1; simp only [hr, hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have := bl_card V0 (0 : Fin 2) (⟨0, hk⟩ : Fin k) ⟨0, by positivity⟩
    simp only at this
    rw [this] at h1
    simp only [cls]; field_simp; push_cast at h1; linear_combination -h1
  · exact hp q
  · exact hr q

theorem noBad (hk : 12 ≤ k) (hℓ : 2 ≤ ℓ) (hH : 2^(k+1) = ℓ * H) (hH1 : 4*((k:ℝ)-1) ≤ H) (hH2 : (H:ℝ) ≤ 8*((k:ℝ)-1))
    (hM : 4*(k:ℝ)^3 ≤ 2^(k+1)) (he : (e:ℝ) ≤ 5*2^(k+1)) {c b : ℝ} (hb : 0 < b) (hcb : -1/c = -b)
    (hbig : 6 ≤ (1 + b/(2*Real.sqrt 2))^(2*ℓ-1)) : NoBad (NN k e ℓ) c := by
  intro z u μ hz hu hrow hsum
  rw [hcb] at hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have h : ∀ a, rs ℓ u a = z * u a + μ := fun a => by rw [← NN_row]; exact hrow a
  have hH0 : 0 < H := by rcases Nat.eq_zero_or_pos H with h | h; · simp [h] at hH
                         · exact h
  obtain ⟨p, r, C, hp, hr, hring⟩ := ring_eq hℓ hH hz0 h
  have hcast : ((2^(k+1) : ℕ) : ZMod (2^(k+1))) = 0 := ZMod.natCast_self _
  have hc := CTLN.Ring.ring_const (u := fun x : ℤ => u (.inl (x : ZMod (2^(k+1))))) (C := C) hℓ hH0
    (fun x => by rw [← hH]; push_cast at hcast ⊢; rw [hcast, add_zero]) hb hz hbig (fun x => by
      have h1 := hring (x : ZMod (2^(k+1)))
      have h2 : (ℓ:ℤ) ∣ x ↔ ℓ ∣ ((x : ZMod (2^(k+1)))).val := by
        have h3 : (((x : ZMod (2^(k+1)))).val : ℤ) = x % ((2^(k+1) : ℕ) : ℤ) := ZMod.val_intCast x
        have h4 : (ℓ:ℤ) ∣ ((2^(k+1) : ℕ) : ℤ) := by rw [hH]; exact_mod_cast dvd_mul_right ℓ H
        rw [← Int.natCast_dvd_natCast, h3]; exact (EuclideanDomain.dvd_mod_iff h4).symm
      push_cast
      rw [h1]; congr 2
      by_cases h5 : (ℓ:ℤ) ∣ x
      · rw [if_pos h5, if_pos (h2.1 h5)]
      · rw [if_neg h5, if_neg fun h => h5 (h2.2 h)])
  have hv : ∀ x : ZMod (2^(k+1)), u (.inl x) = C/(z^2+8) := fun x => by
    have := hc (x.val : ℤ)
    simpa using this
  have hk0 : 0 < k := by omega
  have hcl := const_cls hk0 hz0 h hv hp hr
  generalize C/(z^2+8) = V0 at hcl
  obtain ⟨α, hα⟩ : ∃ α, α = (8*r-μ)/z := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 2*V0/z := ⟨_, rfl⟩
  rw [← hα, ← hγ] at hcl
  rw [hcl] at h hsum
  rw [tot_cls _ _ _ _ _ hk0] at hsum
  have e1 := h (.inl 0)
  rw [rs_v_cls _ _ _ _ _ hℓ hH] at e1
  have e4 := h (.inr (.inr (.inr (.inl 0))))
  rw [rs_p_cls _ _ _ _ _ hk0] at e4
  have e5 := h (.inr (.inr (.inr (.inr 0))))
  rw [rs_r_cls _ _ _ _ _ hk0] at e5
  simp only [cls] at e1 e4 e5
  have pk : (2:ℂ)^k = 2^(k+1)/2 := by rw [pow_succ]; ring
  have pk1 : (2:ℂ)^(k-1) = 2^(k+1)/4 := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring
  rw [pk] at e1 e5 hsum; rw [pk1] at e4 e5
  have hM8 : (8192:ℝ) ≤ 2^(k+1) := by
    calc (8192:ℝ) = 2^13 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = 2^(k+1) := ⟨_, rfl⟩
  have hMc : (2:ℂ)^(k+1) = (M:ℂ) := by rw [hMd]; push_cast; rfl
  rw [hMc] at e1 e4 e5 hsum
  rw [← hMd] at hM he hM8
  have hkr : (12:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨s0, s1, s3, s4, sD⟩ := CTLN.NAlg.signs hkr hM hH1 hH2 hM8 (Nat.cast_nonneg e) he rfl rfl rfl rfl rfl
  have hf := CTLN.NAlg.quartic s0 s1 s3 s4 sD (w := -z) (by simp; linarith)
  obtain ⟨z1, z2, z3, z4, z5⟩ := CTLN.NAlg.elim (k := (k:ℂ)) (M := (M:ℂ)) (H := (H:ℂ)) (e := (e:ℂ)) (z := z) (μ := μ)
    (v := V0) (α := α) (γ := γ) (p := p) (r := r)
    (by linear_combination -e1) (by rw [hα]; field_simp; ring) (by rw [hγ]; field_simp)
    (by linear_combination -e4) (by linear_combination -e5) (by linear_combination hsum) (by
      intro h0; apply hf; push_cast; linear_combination h0)
  apply hu; rw [hcl, z1, z2, z3, z4, z5]
  funext a
  rcases a with x | b | q | q | q <;> simp [cls]

end CTLN.NGraph
