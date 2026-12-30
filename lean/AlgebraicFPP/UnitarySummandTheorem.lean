import AlgebraicFPP.StandardExistence
import AlgebraicFPP.UnitaryRealizationSigns

/-! The unitary summand theorem used in the four classical families. -/
set_option autoImplicit false
namespace ClassicalFPP

/-- Existence, the first-level sign comparisons, and uniqueness of
the constituent containing the prescribed compact type. -/
theorem unitary_summand_inputs : UnitarySummandInputs :=
  unitary_realizations.summands

end ClassicalFPP
