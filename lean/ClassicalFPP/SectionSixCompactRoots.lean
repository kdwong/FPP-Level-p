import ClassicalFPP.SectionSixCompactCoordinates

/-! Roots of the original compact algebra from its diagonal matrix Cartan. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)

theorem signature_compact_root_range
    (hθ : P.theta = signatureRealCartan E I F K)
    (w : OrthogonalCompactIndex E I F K → Module.Dual ℂ D.h)
    (hdiag : ∀ T : D.h, (signatureCompactLieHom E I F K P T.val).val =
      Matrix.diagonal (fun i ↦ w i T)) :
    Set.range (fun α : D.h.root ↦ α.val.toLinear) =
      {ν | ∃ i j, orthogonalRowColor E I F K i = orthogonalRowColor E I F K j ∧
        i ≠ orthogonalCompactOpposite E I F K j ∧ ν ≠ 0 ∧ ν = w i - w j} := by
  exact compactRoot_range_eq_matrix_differences D.h _
    (orthogonalCompactOpposite_involutive E I F K) _ (signatureCompactLieHom E I F K P)
    (signatureCompactLieHom_injective E I F K P) w hdiag
    (signatureCompactLieHom_theta E I F K P hθ) (signatureCompact_rootVector_lift E I F K P hθ)

end ClassicalFPP.SectionSix
