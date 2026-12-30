import SharedGK.Modules.Basic
import AlgebraicFPP.ColumnBasisChange
import AlgebraicFPP.UnitaryColumnConjugation
import AlgebraicFPP.UnitaryColumnTangent

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven

open SectionSix ABPTV.InvariantDifferentials

/-- The defining rational representation of the compact unitary group
with an arbitrary finite set of indices. -/
def compactColumnData (J : Type) [Fintype J] [DecidableEq J] : CompactColumnData J := by
  let n := Fintype.card J
  letI := unitary_finite_type n
  exact columnsInBasis (compactUnitaryDefiningRepresentation n 0) (Pi.basisFun ℂ (Fin n))
    (Fintype.equivFin J).symm (unitaryRealization n)
    ⟨defining_columns_injective n, defining_columns_surjective n⟩
    (defining_columns_real n) (defining_columns_faithful n)

end ClassicalFPP.CompactFactor
