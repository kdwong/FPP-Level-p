import ClassicalFPP.SectionFourZeroSignCoordinates

/-! A closed embedding of the sign torus in the ambient compact group. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- Every coordinate of the diagonal sign group is the restriction of
a diagonal entry of the symplectic matrix. The monomials in the
coordinates form a basis of the coordinate algebra. -/
theorem zeroSignRestriction_surjective (n : ℕ) :
    Function.Surjective (zeroSignRestriction n) := by
  classical
  let u (i : Fin n) := compactComplexDefiningMatrix n (.inl i) (.inl i)
  have hu (i : Fin n) : zeroSignRestriction n (u i) = zeroSignCoordinate n i := by
    change ((compactComplexDefiningMatrix n).map (zeroSignRestrictionAlgHom n)) (.inl i) (.inl i) = _
    rw [zeroSignRestrictionAlgHom_matrix, zeroSignMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply_eq]
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    let S := Finset.univ.filter fun i ↦ a.toAdd i = 1
    have h : (∏ i ∈ S, Multiplicative.ofAdd (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) = a := by
      apply Multiplicative.toAdd.injective
      funext i
      rw [toAdd_prod, Finset.sum_apply]
      change (∑ j ∈ S, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i) = a.toAdd i
      simp only [Pi.single_apply, Finset.sum_ite_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (show ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t by decide) _
    refine ⟨∏ i ∈ S, u i, ?_⟩
    rw [map_prod]
    simp_rw [hu]
    change (∏ i ∈ S, MonoidAlgebra.of ℂ (ZeroSignCharacters n)
        (Multiplicative.ofAdd (Pi.single i 1))) = _
    rw [← map_prod, h]
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | smul z x hx =>
    obtain ⟨x', rfl⟩ := hx
    exact ⟨z • x', map_smul _ _ _⟩

end ClassicalFPP.SectionFour
