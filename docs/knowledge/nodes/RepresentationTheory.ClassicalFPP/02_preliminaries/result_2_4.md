---
id: classical_fpp.result_2_4
title: Theorem 2.4 — Hermiticity and the Cartan twist
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.external_hermitian_statement
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 5, Theorem 2.4
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.HCHermitianCriterion
  - AlgebraicFPP.CartanTwistCriterion
  declarations:
  - ClassicalFPP.ABPTV.HermitianCriterionStatement
  - ClassicalFPP.ABPTV.cartanTwist_iff_hermitian_of_pairing
  - ClassicalFPP.ABPTV.hermitianCriterion_of_compactRealForm
---

# 2.4 — Hermiticity and the Cartan twist

**Statement.** For an irreducible module $`X`$ with real infinitesimal character, $`X`$ is Hermitian if and only if $`X\simeq X^\theta`$. In particular this holds if $`\theta=\mathrm{Ad}(k)`$ for some $`k\in K`$.

**Reference.** [DM, Lemma 2.4], cited on p. 5. In the inner case the action of $`k`$ intertwines the representation and its twist.

## Cited theorem

The full statement is cited. The equivalence is proved separately given a nonzero invariant pairing for the compact real form. The [bottom-layer theorem](result_2_3.md) is independent of the criterion.

[Reference](../../../paper/cited-results.md) · [Integral specialization](../../../paper/admissions.md#5-the-cartan-involution)

**Lean.** [`HermitianCriterionStatement`](../../../../../lean/AlgebraicFPP/HCHermitianCriterion.lean#L33) · [`cartanTwist_iff_hermitian_of_pairing`](../../../../../lean/AlgebraicFPP/CartanTwistCriterion.lean#L85) · [`hermitianCriterion_of_compactRealForm`](../../../../../lean/AlgebraicFPP/CartanTwistCriterion.lean#L103)
