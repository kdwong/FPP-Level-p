import ClassicalFPP.ProductCoordinateTangent

/-! Naturality of compact tangent projections under an actual
equivalence of coordinate Hopf algebras. -/

noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

section Equivalence

variable {A B C : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]

/-- Contravariant differentiation cancels an equivalence followed by
its inverse in the coordinate restriction. -/
theorem coordinateTangentMap_equiv_inverse_comp (e : B ≃ₐc[ℂ] C) (f : A →ₐc[ℂ] C) :
    (coordinateTangentMap (e.symm.toBialgHom.comp f)).comp
      (coordinateTangentMap e.toBialgHom) = coordinateTangentMap f := by
  rw [← coordinateTangentMap_comp]
  congr 1
  apply BialgHom.ext
  intro a
  exact e.apply_symm_apply (f a)

theorem coordinateTangentMap_equiv_inverse_comp_apply
    (e : B ≃ₐc[ℂ] C) (f : A →ₐc[ℂ] C) (D : AlgebraicGroupLieAlgebra ℂ C) :
    coordinateTangentMap (e.symm.toBialgHom.comp f)
      (coordinateTangentMap e.toBialgHom D) = coordinateTangentMap f D :=
  congrArg (fun h ↦ h D) (coordinateTangentMap_equiv_inverse_comp e f)

end Equivalence

end ClassicalFPP.SectionFour
