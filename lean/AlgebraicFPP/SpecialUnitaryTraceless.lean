import AlgebraicFPP.UnitaryTangentRange
import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryColumnDifferential
import AlgebraicFPP.UnitaryDeterminantKernel
import AlgebraicFPP.UnitaryRowSupport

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q

local notation "s₀" => restriction (specialCompact p q)
local notation "A₀" => realCoordinate (specialCompact p q)

/-- The tangent Lie algebra of the determinant-one group in the
standard compact product is the traceless block-diagonal algebra. -/
theorem specialCompact_tangent [NeZero (p+q)] (X : UnitaryMatrixLie p q) :
    (∃ D, (P₀).inclusion (coordinateTangentMap (s₀) D) = X) ↔
      X ∈ UnitarySection.compact (UnitarySection.row p q) ∧ X.trace = 0 := by
  refine range_at_zero (coordinateTangentMap (s₀)) (P₀).inclusion
    (fun Y ↦ Y ∈ UnitarySection.compact (UnitarySection.row p q))
    (fun Y ↦ Y.trace = 0) ?_ (unitary_tangent_range p q) X
  intro D
  exact (character_tangent_iff (s₀) (surjective _) (U).det
    (specialCompact_det p q) (specialCompact_equation p q).1 D).trans
      (iff_of_eq (congrArg (fun z : ℂ ↦ z = 0) (unitary_columns_trace p q D)))

end ClassicalFPP.CompactFactor
