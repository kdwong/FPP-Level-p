---
id: classical_fpp.result_10_2
title: Corollary 10.2 — Finite central quotients of products
kind: theorem
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_1_1
- classical_fpp.result_2_1
- classical_fpp.result_10_1
- classical_fpp.products
- classical_fpp.first_level_core
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 69, Corollary 10.2
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.ClassicalCasesCorollary102
  declarations:
  - ClassicalFPP.ABPTV.corollary102_of_classical_cases
---

# 10.2 — Finite central quotients of products

**Statement.** The conclusion of [Theorem 1.1](../../../paper/01.md#L12), with the same weakly good hypothesis, holds for a finite central quotient of a product of the groups in that theorem.

**Proof.** By [Lemma 10.1](../../../paper/10.md#L7) work on the product. Write $X=\boxtimes_i X_i$. Each factor is Hermitian. The form is a nonzero real multiple of the tensor product, and the lowest types form the product of the lowest-type sets by additivity of the squared norm. A factor violating the bound cannot admit proper weakly good induction, since tensoring such a realization with the other factors would give one for $X$. Apply [Theorem 1.1](../../../paper/01.md#L12) to that factor and tensor its two vectors with the same nonisotropic lowest-type vectors elsewhere. Both values acquire the same nonzero real multiplier and therefore retain opposite signs. $\square$

## Lean verification

For a nonempty finite product the first-level assertion follows under the hypotheses of the classical cases and the specified compatibility of the compact covering. These conditions remain in the Lean theorem.

[`corollary102_of_classical_cases`](../../../../../lean/AlgebraicFPP/ClassicalCasesCorollary102.lean#L24) · [Hypotheses and proof](../../../../../lean/verification/ClassicalCases.md)
