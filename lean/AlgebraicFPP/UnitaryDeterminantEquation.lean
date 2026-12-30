import SharedGK.Modules.Basic
import ClassicalFPP.PointRepresentation
import ClassicalFPP.ComplexPointHom
import AlgebraicFPP.RealSubgroupClosure
import ClassicalFPP.SectionSixCompactUnitaryPointImage

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val

/-- The subgroup of the real compact points on which the product
of the two determinants is one. -/
def specialCompact : Subgroup (WithConv ((L) →ₐ[ℝ] ℝ)) :=
  (LinearMap.det.comp ((pointRepresentation (compactUnitaryDefiningRepresentation p q)).comp
    (complexPointHom (L)))).ker

theorem specialCompact_iff (s : WithConv ((L) →ₐ[ℝ] ℝ)) :
    s ∈ specialCompact p q ↔ complexPoint (L) s.ofConv (U).det = 1 := by
  rw [AlgHom.map_det,AlgHom.mapMatrix_apply,← compactUnitaryDefiningRepresentation_point]
  change _ ↔ (LinearMap.toMatrix' (atPoint (complexPoint (L) s.ofConv)
    (compactUnitaryDefiningRepresentation p q))).det = 1
  rw [LinearMap.det_toMatrix']
  rfl

theorem specialCompact_det :
    restriction (specialCompact p q) (U).det = 1 := by
  apply separating (specialCompact p q)
  intro s
  rw [complex_restrict,(specialCompact_iff p q _).mp s.property,map_one]

end ClassicalFPP.CompactFactor
