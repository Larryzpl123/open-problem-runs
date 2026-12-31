import LocalMax.Fourier

/-! # An orthonormal basis adapted to the degree filtration with a weight -/

open Finset BigOperators InnerProductSpace

namespace LocalMax

variable {n : ℕ}

/-- For a positive weight `w` there is an orthonormal basis `b S` of functions on the cube, indexed by
`S : V n`, such that `b S = √w · a` with `deg a ≤ wt S`, and `b S` is orthogonal to `√w · a`
whenever `deg a < wt S`. -/
theorem exists_adapted (w : V n → ℝ) (hw : ∀ x, 0 < w x) :
    ∃ b : V n → V n → ℝ,
      (∀ S T, ∑ x, b S x * b T x = if S = T then 1 else 0) ∧
      (∀ S, ∃ a ∈ Deg n (wt S), ∀ x, b S x = √(w x) * a x) ∧
      (∀ S k a, k < wt S → a ∈ Deg n k → ∑ x, b S x * (√(w x) * a x) = 0) := by
  classical
  let N := Fintype.card (V n)
  let e0 : Fin N ≃ V n := (Fintype.equivFin (V n)).symm
  let σ := Tuple.sort (fun i => wt (e0 i))
  let e : Fin N ≃ V n := σ.trans e0
  have hmono : Monotone fun i => wt (e i) := Tuple.monotone_sort (fun i => wt (e0 i))
  let v : Fin N → EuclideanSpace ℝ (V n) := fun i => WithLp.toLp 2 (fun x => √(w x) * chi (e i) x)
  have hsq : ∀ x, √(w x) ≠ 0 := fun x => (Real.sqrt_pos.2 (hw x)).ne'
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h2 := (Fintype.linearIndependent_iff.1 (chi_linIndep (n := n))) (fun S => g (e.symm S)) (by
      funext x
      have := congrArg (fun u : EuclideanSpace ℝ (V n) => u x) hg
      simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at this
      rw [← e.sum_comp]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Equiv.symm_apply_apply]
      have h3 : √(w x) * ∑ i, g i * chi (e i) x = 0 := by
        rw [← this, mul_sum]; exact sum_congr rfl fun i _ => by ring
      exact (mul_eq_zero.1 h3).resolve_left (hsq x)) (e i)
    simpa using h2
  let g := gramSchmidtNormed ℝ v
  have hg : Orthonormal ℝ g := gramSchmidtNormed_orthonormal hli
  have inner_eq : ∀ u u' : EuclideanSpace ℝ (V n), inner ℝ u u' = ∑ x, u x * u' x := by
    intro u u'
    rw [PiLp.inner_apply]; exact sum_congr rfl fun x _ => by simp [mul_comm]
  refine ⟨fun S x => g (e.symm S) x, ?_, ?_, ?_⟩
  · intro S T
    have := (orthonormal_iff_ite.1 hg) (e.symm S) (e.symm T)
    rw [inner_eq] at this
    simpa using this
  · intro S
    have hm : g (e.symm S) ∈ Submodule.span ℝ (v '' Set.Iic (e.symm S)) :=
      Submodule.smul_mem _ _ (gramSchmidt_mem_span ℝ v le_rfl)
    have : ∀ u ∈ Submodule.span ℝ (v '' Set.Iic (e.symm S)),
        ∃ a ∈ Deg n (wt S), ∀ x, u x = √(w x) * a x := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, hi, rfl⟩
        refine ⟨chi (e i), chi_mem ?_, fun x => rfl⟩
        have := hmono (Set.mem_Iic.1 hi)
        simpa using this
      · exact ⟨0, Submodule.zero_mem _, fun x => by simp⟩
      · rintro u u' _ _ ⟨a, ha, h⟩ ⟨a', ha', h'⟩
        exact ⟨a + a', Submodule.add_mem _ ha ha', fun x => by simp [h, h', mul_add]⟩
      · rintro c u _ ⟨a, ha, h⟩
        exact ⟨c • a, Submodule.smul_mem _ _ ha, fun x => by simp [h]; ring⟩
    exact this _ hm
  · intro S k a hk ha
    refine Submodule.span_induction
      (p := fun a _ => ∑ x, g (e.symm S) x * (√(w x) * a x) = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨T, hT, rfl⟩
      have hlt : e.symm T < e.symm S := by
        by_contra hcon
        have := hmono (not_lt.1 hcon)
        simp at this; omega
      have h0 : inner ℝ (g (e.symm S)) (v (e.symm T)) = 0 := by
        simp only [g, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℝ v hlt, mul_zero]
      rw [inner_eq] at h0
      simpa [v] using h0
    · simp
    · intro u u' _ _ h h'
      simp only [Pi.add_apply, mul_add, sum_add_distrib, h, h', add_zero]
    · intro c u _ h
      have : ∑ x, g (e.symm S) x * (√(w x) * (c • u) x) = c * ∑ x, g (e.symm S) x * (√(w x) * u x) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by simp; ring
      rw [this, h, mul_zero]

end LocalMax
