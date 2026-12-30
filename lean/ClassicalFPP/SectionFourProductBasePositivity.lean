import ClassicalFPP.SectionFourPairFormScaling

/-! Positivity of a tensor factor with a fixed spectator. -/

noncomputable section
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

section Tensor

variable {U W V : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  (E : U ⊗[ℂ] W →ₗ[ℂ] V) (hE : Function.Injective E)
  (BY : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (BW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
  (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hBW : BW.IsSymm)
  (hform : ∀ u w, B (E (u ⊗ₜ[ℂ] w)) (E (u ⊗ₜ[ℂ] w)) = BY u u * BW w w)
  (S : Submodule ℂ U) (T : Submodule ℂ W) (R : Submodule ℂ V)
  (hmem : ∀ u ∈ S, ∀ w ∈ T, E (u ⊗ₜ[ℂ] w) ∈ R)
  (hpos : ∀ v ∈ R, v ≠ 0 → 0 < (B v v).re)

include hE hBW hform hmem hpos

/-- A fixed spectator sign normalizes the first factor on every
subspace whose tensor images lie in the positive target subspace. -/
theorem tensorFactor_positive_of_spectator_sign
    (w : W) (hw : w ∈ T) (ε : ℝ) (hε : 0 < ε * (BW w w).re) :
    ∀ u ∈ S, u ≠ 0 → 0 < (((ε : ℂ) • BY) u u).re := by
  have him : (BW w w).im = 0 := Complex.conj_eq_iff_im.mp (hBW.eq w w)
  have hnw : BW w w ≠ 0 := by intro hz; simpa [hz] using hε
  intro u hu hnu
  have hne : E (u ⊗ₜ[ℂ] w) ≠ 0 := by
    intro hz
    have ht := hE (hz.trans (map_zero E).symm)
    have hc := congrArg (fun z : U ⊗[ℂ] W ↦
      TensorProduct.rid ℂ U (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (BW w) z)) ht
    have hs : BW w w • u = 0 := by simpa using hc
    exact hnu ((smul_eq_zero.mp hs).resolve_left hnw)
  have hp := hpos _ (hmem u hu w hw) hne
  rw [hform, Complex.mul_re, him, mul_zero, sub_zero] at hp
  have hout : 0 < ε * (BY u u).re := by
    rcases mul_pos_iff.mp hε with h | h <;> rcases mul_pos_iff.mp hp with k | k
    · exact mul_pos h.1 k.1
    · linarith [h.2, k.2]
    · linarith [h.2, k.2]
    · exact mul_pos_of_neg_of_neg h.1 k.1
  simpa using hout

/-- Positivity of the product determines a single real sign from the
fixed nonisotropic spectator, independently of the first-factor subspace. -/
theorem tensorFactor_positive_after_sign
    (w : W) (hw : w ∈ T) (hnw : BW w w ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε ≠ 0 ∧ 0 < ε * (BW w w).re ∧
      ∀ u ∈ S, u ≠ 0 → 0 < (((ε : ℂ) • BY) u u).re := by
  have him : (BW w w).im = 0 := Complex.conj_eq_iff_im.mp (hBW.eq w w)
  have hr : (BW w w).re ≠ 0 := fun hz ↦ hnw (Complex.ext hz him)
  obtain ⟨ε, hε, hεne, hεpos⟩ :
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε ≠ 0 ∧ 0 < ε * (BW w w).re := by
    by_cases hp : 0 < (BW w w).re
    · exact ⟨1, Or.inl rfl, one_ne_zero, by simpa using hp⟩
    · have hn : (BW w w).re < 0 := (lt_or_gt_of_ne hr).resolve_right hp
      exact ⟨-1, Or.inr rfl, by norm_num, by simpa using neg_pos.mpr hn⟩
  exact ⟨ε, hε, hεne, hεpos,
    tensorFactor_positive_of_spectator_sign E hE BY BW B hBW hform S T R hmem hpos
      w hw ε hεpos⟩

end Tensor

/-- Reciprocal real rescalings leave the product of the two invariant
Hermitian forms unchanged. -/
theorem pairFormRealScale_reciprocal_product
    {A g C h : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
    {Y : Representations P} {W : Representations Q} {γ : PairConjugation P} {δ : PairConjugation Q}
    (HY : Y.InvariantHermitianForm γ) (HW : W.InvariantHermitianForm δ)
    {r : ℝ} (hr : r ≠ 0) (y y' : Y.V) (w w' : W.V) :
    (pairFormRealScale HY r).toForm y y' * (pairFormRealScale HW r⁻¹).toForm w w' =
      HY.toForm y y' * HW.toForm w w' := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [pairFormRealScale_apply, pairFormRealScale_apply, Complex.ofReal_inv,
    mul_mul_mul_comm, mul_inv_cancel₀ hr', one_mul]

end ClassicalFPP.SectionFour
