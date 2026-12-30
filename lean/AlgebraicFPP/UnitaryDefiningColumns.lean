import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCompactUnitaryPair
import AlgebraicFPP.ScalarCircleClosedCoordinates
import AlgebraicFPP.ScalarCircleMatrixAction
import SharedGK.HermitianForms.Hermitian

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open SectionSix TauCeti.GeneralLinear Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxRecDepth 2048
variable (p q : ℕ)
local notation "B" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "I" => Fin (p+q)
local notation "V" => Fin (p+q) → ℂ
local notation "R" => compactUnitaryMatrixPresentation p q

/-- The defining action of the two compact blocks. -/
def unitaryColumns : Representation ℂ (R).K V :=
  (compactUnitaryDefiningGKModule p q).compactAction

theorem unitaryColumns_pair :
    IsGKModule (R).pair (unitaryColumns p q)
      (Matrix.toLinAlgEquiv' : Matrix I I ℂ ≃ₐ[ℂ] Module.End ℂ V).toLieEquiv.toLieHom :=
  (compactUnitaryDefiningGKModule p q).isGK

theorem unitaryColumns_apply (k : (R).K) :
    arrayOf (unitaryColumns p q k) =
      (compactUnitaryFactorUniversal p q).val.map ((R).point k) := by
  unfold unitaryColumns
  rw [← Representations.action_coaction (compactUnitaryDefiningGKModule p q)]
  refine Eq.trans ?_ (compactUnitaryDefiningGKModule_compact p q ((R).point k))
  apply congrArg (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] Matrix I I ℂ)
  exact LinearMap.ext ((R).action_apply _ k)

theorem unitaryColumns_closed : ClosedColumns (R).pair.group (unitaryColumns p q) := by
  let f := compactUnitaryFactorRestriction p q
  refine ⟨(R).coord.toBialgHom.comp f,
    (R).coord.surjective.comp (SectionFour.compactLeviGeneralLinearRestriction_surjective _ _),?_⟩
  intro k i j
  change (R).point k (f (genericMatrix ℂ (p+q) i j)) = arrayOf (unitaryColumns p q k) i j
  rw [unitaryColumns_apply]
  apply congrArg ((R).point k)
  exact congrArg (fun m : Matrix I I B ↦ m i j) (compactUnitaryFactorRestriction_matrix p q)

end ABPTV.ScalarCircle
end ClassicalFPP
