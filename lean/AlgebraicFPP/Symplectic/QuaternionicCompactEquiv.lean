import AlgebraicFPP.Symplectic.QuaternionicCompactMotion
import AlgebraicFPP.Symplectic.QuaternionicCompactRestriction

/-! Compact equivalence under variation of the quaternionic trace parameters. -/

noncomputable section
namespace ClassicalFPP.SectionFive

abbrev quaternionicParameterCompactEquiv
    (s m : ℕ) (lam : Fin s → ℕ) (x y : Fin s → ℝ) :=
  quaternionicResidualCompactMotion s m (quaternionicResidualRegularParameters s)
    (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (quaternionicResidualOrdinaryStandardParameters s m lam y)
    (quaternionicResidualOrdinaryStandardParameters_trivial s m lam x)
    (quaternionicResidualOrdinaryStandardParameters_trivial s m lam y)

end ClassicalFPP.SectionFive
