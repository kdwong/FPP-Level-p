import SharedGK.Modules.Extension
import ClassicalFPP.RationalAdjointPairRestriction

/-! A Lie algebra between two algebraic pairs with the same compact group. -/

noncomputable section
open LieAlgebra
namespace ClassicalFPP.GKCoordinates.Presentation

universe u
variable {A l m g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A l} {Q : GKCoordinates A g}

/-- The action on the intermediate Lie algebra is rational by hypothesis.
The two inclusions determine its tangent action and bracket. -/
def intermediateLie (R : P.Presentation) (T : Q.Presentation) (M : GKCoordinates A m)
    (i : l →ₗ⁅ℂ⁆ m) (hi : i.comp P.inclusion = M.inclusion)
    (hc : (i.toLinearMap.rTensor A).comp P.adjoint.coact = M.adjoint.coact.comp i.toLinearMap)
    (j : m →ₗ⁅ℂ⁆ g) (inj : Function.Injective j)
    (hj : j.comp M.inclusion = Q.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp M.adjoint.coact = Q.adjoint.coact.comp j.toLinearMap) :
    M.Presentation := by
  letI := T.pair.finite
  letI : FiniteDimensional ℂ m := FiniteDimensional.of_injective j.toLinearMap inj
  have hu : Function.Injective M.inclusion := by
    intro x y h
    apply T.injective
    rw [← hj, LieHom.comp_apply, LieHom.comp_apply, h]
  exact R.extendLie M hu
    (EnvelopingCoaction.preservesBracket_of_injective _ _ T.preservesBracket j inj ha)
    (adjointDifferential_of_injective Q M j inj hj ha T.adjoint_differential) i hi hc

end ClassicalFPP.GKCoordinates.Presentation
