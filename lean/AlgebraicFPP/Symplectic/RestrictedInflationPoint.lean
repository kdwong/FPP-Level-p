import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.ParabolicInflation

/-! Evaluation of a restricted defining representation after
inflation on the Lie algebra. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation]
  {Q : GKCoordinates B g} [Q.Presentation]
  {T : GKCoordinates B h} [T.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (p : h →ₗ⁅ℂ⁆ g) (hp : p.comp T.inclusion = Q.inclusion)
  (ha : (p.toLinearMap.rTensor B).comp T.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)

theorem inflate_restrictCompact_atPoint (X : Representations.{u} P)
    (c : TauCeti.Comodule ℂ A X.V) (hc : X.coaction = c) (k : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint k (inflate p hp ha (restrictCompact r X)).coaction v =
      atPoint (k.comp r.coordinate.toAlgHom) c v := by
  rw [inflate_coaction,← hc]
  exact restrictCompact_atPoint r X k v

end ClassicalFPP.Representations
