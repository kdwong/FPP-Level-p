---
id: classical_fpp.result_10_2
title: Corollary 10.2 — Finite central quotients of products under the hypotheses of §7
kind: theorem
status: proved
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
  - AlgebraicFPP.ClassicalReferences
  - AlgebraicFPP.ClassicalProductQuotient
  - AlgebraicFPP.ClassicalCasesCorollary102
  - AlgebraicFPP.ClassicalSignatureTransfer
  declarations:
  - ClassicalFPP.ABPTV.corollary102_of_genuine_data
  - ClassicalFPP.ABPTV.corollary102_of_theorem11
  - ClassicalFPP.ABPTV.corollary102_of_classical_cases
  - ClassicalFPP.ABPTV.corollary102_of_genuine_and_classical_data
---

# 10.2 — Finite central quotients of products

**Statement.** Assume the [three hypotheses of §7](../../../paper/dependence.md#the-three-hypotheses-of-section-7) and the [external results](../../../paper/dependence.md#which-assumptions-are-used) for this theorem. The conclusion of [Theorem 1.1](../../../paper/01.md#L12), with the same weakly good hypothesis, holds for a finite central quotient of a product of the groups in that theorem.

**Proof.** By [Lemma 10.1](../../../paper/10.md#L7) work on the product. Write $`X=\boxtimes_i X_i`$. Each factor is Hermitian. The form is a nonzero real multiple of the tensor product, and the lowest types form the product of the lowest-type sets by additivity of the squared norm. A factor violating the bound cannot admit proper weakly good induction, since tensoring such a realization with the other factors would give one for $`X`$. Apply [Theorem 1.1](../../../paper/01.md#L12) to that factor and tensor its two vectors with the same nonisotropic lowest-type vectors elsewhere. Both values acquire the same nonzero real multiplier and therefore retain opposite signs. $`\square`$

## Lean verification

The compatible compact covering preserves the form and the first level. The proof applies the simple-group theorem to a factor outside the bound and uses precisely the same eighteen external results and three hypotheses of §7.

**Assumptions.** [Eighteen external results](../../../paper/dependence.md#which-assumptions-are-used) · [Three hypotheses of §7](../../../paper/dependence.md#the-three-hypotheses-of-section-7)

**Lean.** [`corollary102_of_genuine_data`](../../../../../lean/AlgebraicFPP/ClassicalReferences.lean#L88) · [`corollary102_of_theorem11`](../../../../../lean/AlgebraicFPP/ClassicalProductQuotient.lean#L23) · [`corollary102_of_classical_cases`](../../../../../lean/AlgebraicFPP/ClassicalCasesCorollary102.lean#L24) · [`corollary102_of_genuine_and_classical_data`](../../../../../lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L58)
