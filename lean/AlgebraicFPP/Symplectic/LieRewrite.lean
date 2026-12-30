import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.LieEquivPresentation
import ClassicalFPP.SectionTenCoinducedTransport

/-! Change of Lie coordinates with fixed compact group. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionTen SectionFour

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

namespace GKCoordinates
variable (P : GKCoordinates A g) (j : h ≃ₗ⁅ℂ⁆ g)

def inLie : GKCoordinates A h where
  inclusion := j.symm.toLieHom.comp P.inclusion
  adjoint := transport P.adjoint j.toLinearEquiv

theorem inLie_inclusion : j.toLieHom.comp (P.inLie j).inclusion = P.inclusion :=
  LieHom.ext fun _ ↦ j.apply_symm_apply _

theorem inLie_adjoint :
    (j.toLinearEquiv.toLinearMap.rTensor A).comp (P.inLie j).adjoint.coact =
      P.adjoint.coact.comp j.toLinearEquiv.toLinearMap := by
  letI := P.adjoint
  letI := (P.inLie j).adjoint
  exact (transportHom P.adjoint j.toLinearEquiv).map_coact

instance inLie_presentation [R : P.Presentation] : (P.inLie j).Presentation :=
  R.ofLieEquiv (P.inLie j) j (P.inLie_inclusion j) (P.inLie_adjoint j)

theorem inLie_identifies : Identifies P (P.inLie j) (BialgEquiv.refl ℂ A) j where
  tangent t := by
    change j (j.symm (P.inclusion t)) = P.inclusion (coordinateTangentMap (BialgHom.id ℂ A) t)
    rw [coordinateTangentMap_id,j.apply_symm_apply]
    rfl
  adjoint p x :=
    (atPoint_natural p (c := (P.inLie j).adjoint) (d := P.adjoint)
      j.toLinearEquiv.toLinearMap (P.inLie_adjoint j) x).symm

end GKCoordinates

end ClassicalFPP
