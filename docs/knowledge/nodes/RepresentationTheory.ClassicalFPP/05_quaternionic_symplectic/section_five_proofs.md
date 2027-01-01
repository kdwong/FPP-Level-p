---
id: classical_fpp.section_five_proofs
title: Symplectic contents and the residual representation
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.symplectic_spectral_gap
source:
  spans:
  - artifact: classical-fpp-70
    locator: §5, pp. 31–38
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveQuaternionicLemma51
  - ClassicalFPP.SectionFiveQuaternionicProposition52
  - ClassicalFPP.HighestGradingCoinvariants
  - ClassicalFPP.TensorEigenvalueBound
  - ClassicalFPP.SectionFiveGap
  declarations:
  - ClassicalFPP.SectionFive.original_lemma51_all_ranks
  - ClassicalFPP.SectionFive.original_proposition52
  - ClassicalFPP.realPart_le_of_nonnegative_lowering_weights
  - ClassicalFPP.tensor_sum_eigenvalue_realPart_le
  - ClassicalFPP.SectionFive.exists_moving_line
  - ClassicalFPP.SectionFive.moving_line_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: The computations here concern the residual content blocks, finite-dimensional symplectic exchange maps and compact weights. The application to the selected quotient is given separately in the quaternionic symplectic case.
---

# Symplectic contents and the residual representation

Ordering the two rows, pairing the additional sites and cancelling the residual shift identify the compact inducing factors. The ray inequalities distinguish moving degrees zero and one.

## Lean verification

[`original_lemma51_all_ranks`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicLemma51.lean#L101) · [`original_proposition52`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicProposition52.lean#L66) · [`realPart_le_of_nonnegative_lowering_weights`](../../../../../lean/ClassicalFPP/HighestGradingCoinvariants.lean#L124) · [`tensor_sum_eigenvalue_realPart_le`](../../../../../lean/ClassicalFPP/TensorEigenvalueBound.lean#L66) · [`exists_moving_line`](../../../../../lean/ClassicalFPP/SectionFiveGap.lean#L27) · [`moving_line_bound`](../../../../../lean/ClassicalFPP/SectionFiveGap.lean#L59)

[Detailed supporting calculations in the previous edition](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/nodes/ClassicalFPP.Foundations/section_five_proofs.md)
