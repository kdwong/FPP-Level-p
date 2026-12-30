import ClassicalFPP.SectionSixConnectedCenter
import ClassicalFPP.RelativePairComplex
import AlgebraicFPP.Symplectic.FlowCenter
import AlgebraicFPP.CompactRealization

/-! Every algebraic point of the compact group fixes the enveloping
centre if a connected family of points separates the coordinate algebra. -/
noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

open private ClassicalFPP.LieCochain.pointEnvelopingAlgebra
  ClassicalFPP.LieCochain.pointEnvelopingAlgebra_apply
  ClassicalFPP.LieCochain.point_enveloping_generator from ClassicalFPP.RelativePairComplex

namespace InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing

theorem fixesCenter_of_coaction {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (h : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (EnvelopingCoaction.comodule P.adjoint hP).coact z.val = z.val ⊗ₜ[ℂ] (1 : A))
    (p : A →ₐ[ℂ] ℂ) : FixesCenter (atPointLieEquiv p P.adjoint hP) := by
  let e := atPointLieEquiv p P.adjoint hP
  have he : (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toAlgHom =
      ClassicalFPP.LieCochain.pointEnvelopingAlgebra P hP p := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro X
    change TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e (UniversalEnvelopingAlgebra.ι ℂ X) = _
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
      ClassicalFPP.LieCochain.pointEnvelopingAlgebra_apply,ClassicalFPP.LieCochain.point_enveloping_generator]
    exact congrArg (UniversalEnvelopingAlgebra.ι ℂ) (atPointLieEquiv_apply _ _ _ _)
  intro z
  apply Subtype.ext
  change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toAlgHom z.val = z.val
  rw [he,ClassicalFPP.LieCochain.pointEnvelopingAlgebra_apply]
  change LinearMap.tensorComponent p.toLinearMap
    ((EnvelopingCoaction.comodule P.adjoint hP).coact z.val) = z.val
  rw [h,LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (P : CartanPair A g) [P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]

include K in
theorem compact_fixesCenter (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) :
    FixesCenter (atPointLieEquiv p P.adjoint P.preservesBracket) :=
  fixesCenter_of_coaction P.pairCoordinates P.preservesBracket
    (SectionSix.connected_center_fixed K.complexPoints K.separating K.regular P) p

end InnerConjugacy
end ClassicalFPP
