import SharedGK.HermitianForms.Inertia

/-! Diagonal values under a comparison of positive and negative indices. -/

noncomputable section
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP
universe u v
variable {W : Type u} {V : Type v} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V]
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {S : Submodule ℂ W} {T : Submodule ℂ V}

private theorem diagonal_mul (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (z : ℂ) (x : W) :
    (b (z • x) (z • x)).re = Complex.normSq z * (b x x).re := by
  rw [map_smul, map_smulₛₗ b, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    starRingEnd_apply, Complex.star_def, ← mul_assoc, Complex.mul_conj, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem index_pos_of_diagonal [FiniteDimensional ℂ S]
    (s : ℝ) (x : S) (hx : 0 < s * (b (x : W) (x : W)).re) :
    0 < sSup (definiteDimensions b S s) := by
  have h₀ : x ≠ 0 := by
    intro e
    simp [e] at hx
  let f : (Fin 1 → ℂ) →ₗ[ℂ] S := (LinearMap.proj 0).smulRight x
  have hf (y : Fin 1 → ℂ) : f y = y 0 • x := rfl
  change 1 ≤ _
  apply le_csSup (definiteDimensions_bounded b S s)
  refine ⟨f,?_,?_⟩
  · intro y z h
    rw [hf,hf] at h
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact smul_left_injective ℂ h₀ h
  intro y hy
  have hn : y 0 ≠ 0 := by
    intro he
    exact hy (funext fun i ↦ (congrArg y (Subsingleton.elim i 0)).trans he)
  change 0 < s * (b (y 0 • (x : W)) (y 0 • (x : W))).re
  rw [diagonal_mul, mul_left_comm]
  exact mul_pos (Complex.normSq_pos.mpr hn) hx

private theorem diagonal_of_index_pos (s : ℝ)
    (h : 0 < sSup (definiteDimensions H T s)) :
    ∃ y ∈ T, 0 < s * (H y y).re := by
  by_contra hn
  apply h.not_ge
  apply csSup_le'
  rintro n ⟨f,_,hf⟩
  by_contra h'
  let i : Fin n := ⟨0, by omega⟩
  have h1 : (1 : Fin n → ℂ) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he i : (1 : ℂ) = 0)
  exact hn ⟨f 1,(f 1).property,hf 1 h1⟩

/-- A comparison of both indices suffices for the inclusion of the sets
of diagonal values. Degenerate forms and zero spaces are allowed. -/
theorem diagonalValue_of_inertia_le [FiniteDimensional ℂ S] (hi : inertia b S ≤ inertia H T)
    (x : S) : ∃ y ∈ T, (H y y).re = (b (x : W) (x : W)).re := by
  let a := (b (x : W) (x : W)).re
  have aux (s : ℝ) (ha : 0 < s * a)
      (hle : sSup (definiteDimensions b S s) ≤ sSup (definiteDimensions H T s)) :
      ∃ y ∈ T, (H y y).re = a := by
    obtain ⟨y,hy,hp⟩ := diagonal_of_index_pos s
      ((index_pos_of_diagonal (b := b) s x ha).trans_le hle)
    let c := (s * a) / (s * (H y y).re)
    have hc : 0 < c := div_pos ha hp
    refine ⟨(Real.sqrt c : ℂ) • y, T.smul_mem _ hy, ?_⟩
    rw [diagonal_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hc.le]
    apply mul_left_cancel₀ (left_ne_zero_of_mul ha.ne')
    rw [mul_left_comm]
    exact div_mul_cancel₀ _ hp.ne'
  rcases lt_trichotomy 0 a with h|h|h
  · exact aux 1 (by simpa using h) hi.1
  · exact ⟨0,T.zero_mem,by simpa using h⟩
  exact aux (-1) (by simpa using h) hi.2

end ClassicalFPP
