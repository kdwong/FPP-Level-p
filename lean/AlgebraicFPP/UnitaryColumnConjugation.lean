import AlgebraicFPP.UnitaryCompactRealization
import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryTangentAdjoint
import AlgebraicFPP.FaithfulUnitaryColumns
import ClassicalFPP.SectionSixCompactUnitaryPointImage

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
open ABPTV SectionFour SectionSix TauCeti.GeneralLinear

variable (n : ℕ)
local notation "U₀" => CompactUnitaryFactorAlgebra n 0
local notation "A" => ℂ ⊗[ℝ] (U₀)
local notation "V₀" => Fin n → ℂ
local notation "d₀" => compactUnitaryDefiningRepresentation n 0
local notation "b₀" => Pi.basisFun ℂ (Fin n)
local notation "W₀" => (compactUnitaryFactorUniversal n 0).val

theorem defining_columns_real (X : AlgebraicGroupLieAlgebra ℂ (A)) :
    tangentMatrix (d₀) (b₀) ((CoordinateConjugation.complexification (U₀)).tangent X) =
      -(tangentMatrix (d₀) (b₀) X).conjTranspose := by
  rw [defining_columns_tangent, defining_columns_tangent]
  apply tangent_negative_adjoint _ _ (compactUnitaryFactorUniversal_counit n 0)
  apply column_unitary_identity (ABPTV.InvariantDifferentials.unitaryRealization n)
  intro k
  rw [← compactUnitaryDefiningRepresentation_point]
  exact compactUnitaryPointMatrix_unitary n 0 k

end ClassicalFPP.CompactFactor
