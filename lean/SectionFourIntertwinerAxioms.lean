import ClassicalFPP.SectionFourIntertwinerResults
import ClassicalFPP.SectionFourProposition45Proof
import Lean.Util.CollectAxioms

/-! External dependencies of the specializations in Propositions 4.5 and 4.10. -/

open Lean ClassicalFPP.SectionFour

set_option maxHeartbeats 0 in
run_cmd do
  let decomposition := [``unitary_induction_commutant]
  let operators := [``SplitFlagSeries.normalized_standard_integrals, ``positive_split_intertwiner]
  let sign := decomposition ++ operators
  let enlarged := sign ++ [``split_compact_restriction_quotient, ``positive_relative_lowest_scalar]
  let checks : List (List Name × List Name) := [
    ([], [``OrderedPlateauFlag.descending, ``exists_family_without_prescribed_intertwiners]),
    (decomposition, [``zeroPrincipalStage_tempered_decomposition,
      ``mixedSplitStage_tempered_decomposition]),
    (operators, [``zeroSignFlag_normalized_knappStein_family,
      ``mixedSplitFlag_normalized_knappStein_family]),
    (sign, [``original_proposition45, ``enlarged_initial_quotient]),
    (decomposition ++ [``positive_split_intertwiner], [``prescribed_long_selected_projection]),
    ([``positive_relative_lowest_scalar], [``prescribed_enlarged_normalization]),
    (enlarged, [``enlarged_prescribed_intertwiners, ``enlarged_langlands_family,
      ``enlarged_all_ordered_intertwiners, ``proposition410_prescribed_family,
      ``exists_proposition410_on_lowest, ``original_proposition410])]
  let foundations := [`propext, `Classical.choice, `Quot.sound]
  for (allowed, names) in checks do
    for n in names do
      let some (.thmInfo _) := (← getEnv).find? n | throwError "Expected a theorem for {n}"
      let inputs := (← collectAxioms n).toList.filter (fun a ↦ !foundations.contains a)
      for a in inputs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
      logInfo m!"{n} uses {inputs}"

