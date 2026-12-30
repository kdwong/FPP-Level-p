import AlgebraicFPP.Symplectic.QuaternionicCompactEquiv

/-! Compact equivalence for the ordinary quaternionic family. -/

noncomputable section
namespace ClassicalFPP.SectionFive

/-- Evaluation remains fixed in the inducing coefficient under
variation of the real continuous parameters. -/
abbrev quaternionicResidualOrdinaryStandardModule_exists_compactEquiv
    (s m : ℕ) (lam : Fin s → ℕ) (x y : Fin s → ℝ) :=
  quaternionicParameterCompactEquiv s m lam x y
    (quaternionicResidualOrdinarySymmetricCoefficient s m lam)

end ClassicalFPP.SectionFive
