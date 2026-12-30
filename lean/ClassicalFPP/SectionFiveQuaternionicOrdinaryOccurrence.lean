import AlgebraicFPP.Symplectic.QuaternionicParameterOccurrence

/-! Compact occurrence in the quaternionic standard module. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix
namespace ClassicalFPP.SectionFive

/-- Specialization of compact reciprocity to the finite symmetric
coefficient of the quaternionic standard series. -/
abbrev quaternionicResidualOrdinaryStandardModule_occurs_iff (s m : ℕ)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (lam : Fin s → ℕ) (x : Fin s → ℝ) :=
  quaternionicParameterOccurrence s m lam x
    (quaternionicResidualOrdinarySymmetricCoefficient s m lam) δ

end ClassicalFPP.SectionFive
