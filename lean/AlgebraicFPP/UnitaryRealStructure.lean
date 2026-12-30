import SharedGK.Modules.Basic
import AlgebraicFPP.CompactColumnInvolution
import AlgebraicFPP.UnitaryDefiningColumns
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionSixCompactUnitaryPointImage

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

theorem unitaryColumns_conjugation :
    CompactConjugation (unitaryColumns p q) (compactSigma (R).pointsEquiv) := by
  apply conjugation_of_real_points
  · apply (complexPointFamily_separating_iff
      (fun f : CompactUnitaryFactorAlgebra p q →ₐ[ℝ] ℝ ↦ f)).mpr
    exact SectionFour.compactLeviRealPoint_separating (p+q)
      (SectionFour.compactFactorSignedLevel p q 1)
  · intro i j
    refine ⟨(compactUnitaryFactorUniversal p q).val i j,fun k ↦ ?_⟩
    rw [unitaryColumns_apply]
    rfl
  · intro k
    have hk : (R).point (realPointsIn (R).pointsEquiv k) =
        complexPoint (CompactUnitaryFactorAlgebra p q) k.ofConv :=
      congrArg WithConv.ofConv ((R).pointsEquiv.apply_symm_apply (complexPointHom _ k))
    rw [unitaryColumns_apply,hk,← compactUnitaryDefiningRepresentation_point]
    exact compactUnitaryPointMatrix_unitary p q k.ofConv

end ABPTV.ScalarCircle
end ClassicalFPP
