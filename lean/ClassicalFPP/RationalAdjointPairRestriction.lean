import ClassicalFPP.ParabolicEnvelopingAction
import ClassicalFPP.PairHeckeRestriction
import ClassicalFPP.RationalTangent

/-! Infinitesimal adjoint compatibility descends along an injective
equivariant Lie inclusion. -/

noncomputable section
open LieAlgebra TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

variable {A g h : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- If an injective Lie homomorphism identifies the rational adjoint
action and tangent inclusion of a pair with those of an ambient pair,
then its infinitesimal action is the Lie bracket. -/
theorem adjointDifferential_of_injective
    (P : PairCoordinates A g) (Q : PairCoordinates A h)
    (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
    (hinc : j.comp Q.inclusion = P.inclusion)
    (hadj : (j.toLinearMap.rTensor A).comp Q.adjoint.coact =
      P.adjoint.coact.comp j.toLinearMap)
    (hP : ∀ D x,
      LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact x) =
        ⁅P.inclusion D, x⁆)
    (D : AlgebraicGroupLieAlgebra ℂ A) (x : h) :
    LinearMap.tensorComponent (tangentFunctional A D) (Q.adjoint.coact x) =
      ⁅Q.inclusion D, x⁆ := by
  apply hj
  letI := Q.adjoint
  letI := P.adjoint
  let f : TauCeti.Comodule.Hom ℂ A h g := ⟨j.toLinearMap, hadj⟩
  have he := differential_natural D f x
  have hx := hP D (j x)
  have hi := DFunLike.congr_fun hinc D
  exact he.symm.trans (hx.trans
    ((congrArg (fun y : g ↦ ⁅y, j x⁆) hi).symm.trans
      (LieHom.map_lie j _ _).symm))

end ClassicalFPP
