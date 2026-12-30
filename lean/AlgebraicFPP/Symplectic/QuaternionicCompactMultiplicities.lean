import AlgebraicFPP.Symplectic.QuaternionicCompactRestriction

/-! Compact multiplicities in the quaternionic standard series. -/

noncomputable section
namespace ClassicalFPP.SectionFive

/-- The compact multiplicity identity, uniformly in the inducing coefficient. -/
abbrev quaternionicResidualOrdinaryStandardModule_finrank (s m : ℕ)
    (lam : Fin s → ℕ) (x : Fin s → ℝ) :=
  @quaternionicResidualOrdinaryStandardParameters_multiplicities s m lam x

end ClassicalFPP.SectionFive
