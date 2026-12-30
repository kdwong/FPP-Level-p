import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionSixCompactUnitaryDefining
import AlgebraicFPP.CompactRealization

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

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionFour SectionSix
open scoped OriginalCompactLeviRealPoints

/-- The compact group of real points of a unitary factor with its
usual topology and the regular coordinate functions. -/
def unitaryRealization (n : ℕ) : CompactRealization (CompactUnitaryFactorAlgebra n 0) where
  K := originalCompactLeviMatrixGroup (n+0) (compactFactorSignedLevel n 0 1) ℝ
  point := (compactLeviPointsEquiv _ _ ℝ).symm.toMonoidHom
  separating := compactLeviRealPointHom_separating _ _
  regular := continuous_compactLeviRealPointHom_evaluation _ _

theorem unitary_finite_type (n : ℕ) :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra n 0) :=
  Algebra.FiniteType.of_surjective (compactUnitaryFactorRestriction n 0).toAlgHom
    (compactLeviGeneralLinearRestriction_surjective _ _)

end ClassicalFPP.ABPTV.InvariantDifferentials
