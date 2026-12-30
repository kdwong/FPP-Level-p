import ClassicalFPP.AdjointPairAction
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.ParabolicInflation

/-! The adjoint module after compact restriction and Lie pullback. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation]
  {Q : GKCoordinates B g} [Q.Presentation]
  {T : GKCoordinates B h} [T.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆)
  (p : h →ₗ⁅ℂ⁆ g) (hp : p.comp T.inclusion = Q.inclusion)
  (ha : (p.toLinearMap.rTensor B).comp T.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)

theorem inflate_restrict_adjoint_coaction :
    (inflate p hp ha (restrictCompact r (adjointModule P hP hder))).coaction = Q.adjoint := by
  rw [inflate_coaction]
  apply TauCeti.Comodule.ext
  refine (restrictCompact_coact r (adjointModule P hP hder)).trans ?_
  have hc : (adjointModule P hP hder).coact = P.adjoint.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ A g ↦ c.coact) (adjointModule_coaction P hP hder)
  rw [hc]
  exact r.adjoint_eq.symm

end ClassicalFPP.Representations
