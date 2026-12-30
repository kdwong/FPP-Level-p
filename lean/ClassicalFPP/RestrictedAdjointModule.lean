import ClassicalFPP.AdjointPairAction
import ClassicalFPP.CompactRestrictionFunctor

/-! Restriction of the existing adjoint module with its prescribed adjoint coaction. -/

noncomputable section
open LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- Restriction of the original adjoint module with coaction exactly
that of the prescribed compact restriction. -/
def restrictedAdjoint
    {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (K : GKCoordinates B g) [K.Presentation]
    (r : GKCoordinates.CompactRestriction P K)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hder : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
        TauCeti.Comodule.coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆) :
    Representations.{u} K :=
  restrictCompact r (adjointModule P hP hder)

@[simp] theorem restrictedAdjoint_coaction
    {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (K : GKCoordinates B g) [K.Presentation]
    (r : GKCoordinates.CompactRestriction P K)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hder : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
        TauCeti.Comodule.coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆) :
    (restrictedAdjoint P K r hP hder).coaction = K.adjoint := by
  unfold restrictedAdjoint
  rw [restrictCompact_coaction,adjointModule_coaction]
  exact TauCeti.Comodule.ext r.adjoint_eq.symm

end ClassicalFPP.Representations
