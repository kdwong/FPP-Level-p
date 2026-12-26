import ClassicalFPP.SectionSixInvariantCartanProjection

/-! Invariant-metric chamber projections on the actual orthogonal matrix Cartans. -/

noncomputable section
open Module LieAlgebra Langlands.RootData Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

theorem typeD_regularHeight_root_eval (n : ℕ)
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin n) ℝ)]
    (α : (typeDDiagonalCartan (ι := Fin n)).root) :
    orthogonalWeightFunctional typeDDiagonalDualBasis (orthogonalRegularHeight n)
        ((IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin n))).root α) =
      α.val (typeDPositiveCartanElement n) := by
  have he : orthogonalWeightFunctional typeDDiagonalDualBasis (orthogonalRegularHeight n) =
      LinearMap.applyₗ (R := ℝ) (M := (typeDDiagonalCartan (ι := Fin n))) (typeDPositiveCartanElement n) := by
    apply typeDDiagonalDualBasis.ext
    intro i
    rw [orthogonalWeightFunctional_basis]
    change orthogonalRegularHeight n i = typeDDiagonalDualBasis i (typeDPositiveCartanElement n)
    rw [typeDDiagonalDualBasis_apply]
    change orthogonalRegularHeight n i =
      (Matrix.diagonal (Langlands.signedDiagonalCoordinate (orthogonalRegularHeight n))) (.inl i) (.inl i)
    rw [Matrix.diagonal_apply_eq]
    rfl
  rw [he]
  rfl

theorem typeB_regularHeight_root_eval (n : ℕ)
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeB (Fin n) ℝ)]
    (α : (typeBDiagonalCartan (ι := Fin n)).root) :
    orthogonalWeightFunctional typeBDiagonalDualBasis (orthogonalRegularHeight n)
        ((IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))).root α) =
      α.val (typeBPositiveCartanElement n) := by
  have he : orthogonalWeightFunctional typeBDiagonalDualBasis (orthogonalRegularHeight n) =
      LinearMap.applyₗ (R := ℝ) (M := (typeBDiagonalCartan (ι := Fin n))) (typeBPositiveCartanElement n) := by
    apply typeBDiagonalDualBasis.ext
    intro i
    rw [orthogonalWeightFunctional_basis]
    change orthogonalRegularHeight n i = typeBDiagonalDualBasis i (typeBPositiveCartanElement n)
    rw [typeBDiagonalDualBasis_apply]
    change orthogonalRegularHeight n i =
      (Matrix.diagonal (typeBDiagonalCoordinate (orthogonalRegularHeight n))) (.inr (.inl i)) (.inr (.inl i))
    rw [Matrix.diagonal_apply_eq]
    rfl
  rw [he]
  rfl

theorem typeD_actual_invariant_projection (n : ℕ)
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin n) ℝ)]
    (B : (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin n))).InvariantForm)
    (hpos : ∀ x, x ≠ 0 → 0 < B.form x x)
    (ν p : Module.Dual ℝ (typeDDiagonalCartan (ι := Fin n)))
    (hproj : IsOrthogonalRootProjection typeDDiagonalDualBasis
      (orthogonalPositiveLongRoots typeDDiagonalDualBasis) ν p) :
    IsRootSystemProjection (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin n))) B
      (fun α ↦ 0 < α.val (typeDPositiveCartanElement n)) ν p := by
  have h := typeD_rootSystemProjection_of_invariantForm
    (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin n))) B typeDDiagonalDualBasis
    range_root_typeDDiagonalCartan hpos (orthogonalRegularHeight n)
    (orthogonalRegularHeight_strictAnti n) (orthogonalRegularHeight_positive n) ν p hproj
  unfold IsRootSystemProjection at h ⊢
  simpa only [typeD_regularHeight_root_eval] using h

theorem typeB_actual_invariant_projection (n : ℕ)
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeB (Fin n) ℝ)]
    (B : (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))).InvariantForm)
    (hpos : ∀ x, x ≠ 0 → 0 < B.form x x)
    (ν p : Module.Dual ℝ (typeBDiagonalCartan (ι := Fin n)))
    (hproj : IsOrthogonalRootProjection typeBDiagonalDualBasis
      (orthogonalPositiveShortRoots typeBDiagonalDualBasis ∪
        orthogonalPositiveLongRoots typeBDiagonalDualBasis) ν p) :
    IsRootSystemProjection (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))) B
      (fun α ↦ 0 < α.val (typeBPositiveCartanElement n)) ν p := by
  have h := typeB_rootSystemProjection_of_invariantForm
    (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))) B typeBDiagonalDualBasis
    range_root_typeBDiagonalCartan hpos (orthogonalRegularHeight n)
    (orthogonalRegularHeight_strictAnti n) (orthogonalRegularHeight_positive n) ν p hproj
  unfold IsRootSystemProjection at h ⊢
  simpa only [typeB_regularHeight_root_eval] using h

end ClassicalFPP.SectionSix
