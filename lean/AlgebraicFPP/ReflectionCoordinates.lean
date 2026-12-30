import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionPair

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

namespace ReflectionPair
variable {A B g l : Type} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} {Q : GKCoordinates B l}
  (S : P.Presentation) (R : Q.Presentation) (C : ReflectionPair S.pair R.pair)

/-- The comorphism of the compact inclusion in arbitrary affine coordinates. -/
def coordinateMap : B →ₐc[ℂ] A :=
  S.coord.symm.toBialgHom.comp (C.coord.comp R.coord.toBialgHom)

theorem coordinate_point (k : S.K) :
    R.point (C.i k) = (S.point k).comp (coordinateMap S R C).toAlgHom := by
  apply AlgHom.ext
  intro b
  change R.pair.group.point (C.i k) (R.coord b) = S.pair.group.point k
    (S.coord (S.coord.symm (C.coord (R.coord b))))
  rw [S.coord.apply_symm_apply,C.point]

end ReflectionPair
end ABPTV
end ClassicalFPP
