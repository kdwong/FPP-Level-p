---
id: classical_fpp.result_3_5
title: Lemma 3.5 — Terminal separation in types B and D
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.weak_range_core
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 9, Lemma 3.5
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Theorems 2.3 and 3.1, ambient first-level positivity and the identifications of the unitary types
    inside the selected Levi exclude signed steps greater than one. Lean then proves terminal separation and
    the good-range inequalities. The external good-range irreducibility assertion gives the isomorphism with
    normalized induction. The hypothesis that every absolute coordinate is nonzero is explicit.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeTerminalTransfer
  - ClassicalFPP.SectionThreeTerminalRange
  - ClassicalFPP.BottomLayerApplications
  - ClassicalFPP.SectionThreeSelectedRealization
  declarations:
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeB_positive_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeD_positive_of_bottom_layer_transfer
  - ClassicalFPP.SectionThree.terminal_typeB_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeD_parabolic_good_range
  - ClassicalFPP.UnitarySignatureContext.spectral_steps_le_one_of_theorem23
  - ClassicalFPP.SectionThree.terminal_typeB_realization_of_theorem23
  - ClassicalFPP.SectionThree.terminal_typeD_realization_of_theorem23
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Terminal separation in types B and D

**Statement.** Suppose all blocks are positive unitary blocks, every absolute coordinate is nonzero, and the signed gap witness of [[node:classical_fpp.result_3_1|Theorem 3.1]] transfers on each chain. Under [[node:classical_fpp.result_2_2|Hypothesis 2.2]] a type $B$ or $D$ terminal violation gives good-range induction from the full unitary Levi.

**Proof.**

1. At a change of sign the gap is at least $2a_n$ in type $B$ and at least $a_{n-1}+a_n$ in type $D$, for decreasing absolute coordinates $a_i$. A terminal violation therefore contradicts transfer. Positive block means force positive signed coordinates; the remaining off-Levi pairings are positive. $\square$

**Scope.** Theorems 2.3 and 3.1, ambient first-level positivity and the identifications of the unitary types inside the selected Levi exclude signed steps greater than one. Lean then proves terminal separation and the good-range inequalities. The external good-range irreducibility assertion gives the isomorphism with normalized induction. The hypothesis that every absolute coordinate is nonzero is explicit.

**Existing declarations.** `ClassicalFPP.SectionThree.terminal_typeB_parabolic_good_range`, `ClassicalFPP.SectionThree.terminal_typeD_parabolic_good_range`, `ClassicalFPP.UnitarySignatureContext.spectral_steps_le_one_of_theorem23`, `ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeB_positive_of_bottom_layer_transfer`, `ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeD_positive_of_bottom_layer_transfer`, `ClassicalFPP.SectionThree.terminal_typeB_realization_of_theorem23`, `ClassicalFPP.SectionThree.terminal_typeD_realization_of_theorem23`, `ClassicalFPP.SectionThree.proper_good_range_realization_of_selected_subquotient`.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Hypothesis 2.2]], [[node:classical_fpp.result_2_3|Theorem 2.3]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.weak_range_core|Passage from good range to weakly good range]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 9](../../../../paper/FPP_Classical_Revised.pdf#page=9) · [TeX source, line 392](../../../../paper/FPP_Classical_Revised.tex#L392).
