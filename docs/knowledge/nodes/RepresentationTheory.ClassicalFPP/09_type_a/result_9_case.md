---
id: classical_fpp.result_9_case
title: Real and quaternionic special linear groups in Section 9.3
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_1
- classical_fpp.result_9_2
source:
  spans:
  - artifact: classical-fpp-70
    locator: pp. 66–67, proof of Theorem 1.1 in §9
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.RealPlaneInduction
  - AlgebraicFPP.GeneralLinearFirstLevel
  declarations:
  - ClassicalFPP.SectionNine.TypeBD.Matrices.FullPlaneFlag.restriction_iso
  - ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_real_linear_case
  - ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_quaternionic_linear_case
---

# The connected groups in [Theorem 1.1](../../../paper/01.md#L12)

Remove the positive scalar factor. In the real case use extension or induction from the positive-determinant subgroup. A reflection reversing the form already gives opposite signs. For an invariant extension or two conjugate summands, the restriction argument on pp. 66–67 locates a negative vector on the correct side. Apply [Proposition 9.2](../../../paper/09.md#L21).

## Lean verification

The restriction to the positive component and the first-level conclusions for real special linear groups of rank at least two and quaternionic special linear groups use no hypothesis of §7. The separate result for the full real group in dimension two uses entry 12(c).

**Lean.** [`restriction_iso`](../../../../../lean/AlgebraicFPP/RealPlaneInduction.lean#L91) · [`theorem11_real_linear_case`](../../../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L47) · [`theorem11_quaternionic_linear_case`](../../../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L100) · [Proof by cases](../../../../../lean/AlgebraicFPP/Paper.lean#L49) · [Assumptions](../../../paper/dependence.md)

For real dimension two the connected case is the unitary case. See the [restriction to the positive component](../../../paper/Justification.md#restriction-to-the-positive-component).
