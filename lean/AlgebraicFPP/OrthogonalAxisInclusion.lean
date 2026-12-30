import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixOriginalFullRoots

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem basis_of_coordinates_inclusion {I J H K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K]
    (q : H ≃ₗ[ℂ] ((I → ℂ) × (J → ℂ))) (qc : K ≃ₗ[ℂ] (I → ℂ)) (i : K →ₗ[ℂ] H)
    (hi : ∀ T, q (i T) = (qc T, 0)) (k : I) :
    Basis.ofEquivFun (q.trans (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ).symm)
        (.inl k) = i (Basis.ofEquivFun qc k) := by
  simp only [Basis.coe_ofEquivFun]
  change q.symm (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ (Pi.single (.inl k) 1)) =
    i (qc.symm (Pi.single k 1))
  apply q.injective
  rw [q.apply_symm_apply,hi,qc.apply_symm_apply,sumArrow_single_left]

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

/-- The axes of the two compact orthogonal factors are precisely the
initial coordinate axes of the full Cartan, even with two odd blocks. -/
theorem signature_full_axis_compact (i : I ⊕ K) :
    (signatureOriginalFullCartanBasis E I F K P hθ D Q C hD (.inl i)).val =
      (Basis.ofEquivFun (signatureChosenCompactCartanEquiv E I F K P D hθ hD) i).val.val := by
  have hx : signatureOriginalFullCartanBasis E I F K P hθ D Q C hD (.inl i) =
      C.includeCompact (Basis.ofEquivFun (signatureChosenCompactCartanEquiv E I F K P D hθ hD) i) :=
    basis_of_coordinates_inclusion
      (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD)
      (signatureChosenCompactCartanEquiv E I F K P D hθ hD) C.includeCompact
      (signatureNormalizedFullCartanCoordinateEquiv_include E I F K P hθ D Q C hD) i
  exact (congrArg Subtype.val hx).trans (C.include_eq _)

end ClassicalFPP.SectionSix
