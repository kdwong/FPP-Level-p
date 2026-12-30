import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates
import ClassicalFPP.GKModuleMatrixAction

/-! The actual two-dimensional Lie action and determinant differential on a quaternionic line. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The two defining coordinates, as column vectors indexed by `Fin 2`. -/
def quaternionicResidualRegularFibreMatrixCoordinates : (U).V ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (quaternionicResidualRegularFibreCoordinates s m i).trans (LinearEquiv.finTwoArrow ℂ ℂ).symm

local notation "E" => quaternionicResidualRegularFibreMatrixCoordinates s m i

/-- The actual ordinary Levi action on a single quaternionic line. -/
def quaternionicResidualRegularFibreLieHom : L →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  Representations.matrixLieAction U E

theorem quaternionicResidualRegularFibreLieHom_action (X : L) (v : (U).V) :
    (E) ((U).action X v) = (quaternionicResidualRegularFibreLieHom s m i X).mulVec ((E) v) :=
  Representations.matrixLieAction_apply U E X v

/-- The logarithmic determinant differential of the actual defining line coefficient. -/
def quaternionicResidualRegularFibreTrace : L →ₗ[ℂ] ℂ :=
  Representations.actionTrace U

theorem quaternionicResidualRegularFibreTrace_matrix (X : L) :
    quaternionicResidualRegularFibreTrace s m i X =
      (quaternionicResidualRegularFibreLieHom s m i X).trace :=
  Representations.actionTrace_matrix U E X

/-- The determinant differential is rationally invariant under the full
actual compact stabilizer, by the existing pair determinant character. -/
theorem quaternionicResidualRegularFibreTrace_adjoint (X : L) :
    (quaternionicResidualRegularFibreTrace s m i).rTensor B ((M).adjoint.coact X) =
      quaternionicResidualRegularFibreTrace s m i X ⊗ₜ[ℂ] (1 : B) :=
  Representations.actionTrace_adjoint U X

end ClassicalFPP.SectionFive
