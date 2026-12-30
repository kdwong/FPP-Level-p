import AlgebraicFPP.Symplectic.QuaternionicCharacterOccurrence
import AlgebraicFPP.Symplectic.QuaternionicCompactRestriction

/-! Occurrence under the quaternionic trace correction. -/

noncomputable section
namespace ClassicalFPP.SectionFive

abbrev quaternionicParameterOccurrence
    (s m : ℕ) (lam : Fin s → ℕ) (x : Fin s → ℝ) :=
  quaternionicResidualCharacterOccurrence s m (quaternionicResidualRegularParameters s)
    (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (quaternionicResidualOrdinaryStandardParameters_trivial s m lam x)

end ClassicalFPP.SectionFive
