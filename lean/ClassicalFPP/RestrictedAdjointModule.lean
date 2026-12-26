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

namespace ClassicalFPP.GKModule

attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- Restriction of the original adjoint module with coaction exactly
that of the prescribed compact restriction. -/
def restrictedAdjoint
    {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g]
    (P : PairCoordinates A g) (K : PairCoordinates B g)
    (r : PairCoordinates.CompactRestriction P K)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hder : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
        TauCeti.Comodule.coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆) :
    GKModule.{u} K := by
  let Y := GKModule.restrictCompact r (GKModule.adjointModule P hP hder)
  have he : Y.coaction = K.adjoint := by
    apply TauCeti.Comodule.ext
    exact r.adjoint_eq.symm
  exact { Y with
    coaction := K.adjoint
    compatible := by
      refine (PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
      · exact by rw [← he]; exact Y.differential
      · let cov (c : TauCeti.Comodule ℂ B Y.V) : Prop :=
          letI := K.adjoint
          letI := c
          letI := TauCeti.Comodule.tensor ℂ B g Y.V
          ∃ f : TauCeti.Comodule.Hom ℂ B (g ⊗[ℂ] Y.V) Y.V,
            f.toLinearMap = TensorProduct.lift Y.action.toLinearMap
        exact (congrArg cov he).mp Y.covariance }

end ClassicalFPP.GKModule
