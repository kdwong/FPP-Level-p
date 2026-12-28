---
id: classical_fpp.rational_compact_induction
title: Algebraic Frobenius reciprocity in the compact picture
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_pair_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-compactinduction
    locator: line 189, ClassicalFPP.CompactInduction.frobeniusReciprocity
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactInduction
  - ClassicalFPP.ParabolicNormalization
  declarations:
  - ClassicalFPP.CompactInduction.cotensor
  - ClassicalFPP.normalizedInducingAction
  - ClassicalFPP.normalizedInducingAction_eq_of_vanishes
  - ClassicalFPP.CompactInduction.frobeniusReciprocity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic Frobenius reciprocity in the compact picture

**Statement.** Let $A=\mathcal O(K)$ and $B=\mathcal O(C)$, with $C=K\cap M$, and let $r:A\to B$ be restriction. For a rational $C$-module $V$, its algebraically coinduced compact module is the cotensor product $V\square_B A$. For every rational $K$-module $U$, evaluation at the identity gives $\operatorname{Hom}_K(U,V\square_B A)\simeq\operatorname{Hom}_C(U|_C,V)$. The infinitesimal normalization on the inducing Lie algebra adds the scalar character $\nu+\frac12\operatorname{tr}(\operatorname{ad}|_{\mathfrak n})$, where $\mathfrak n$ is the nilradical.

**Proof plan.**

1. Use $V\otimes A$ with the coaction on its second factor. The cotensor product is the kernel of the difference of the two maps induced by the inducing coaction and restriction to $B$. Contract with the counit for evaluation at the identity. Coassociativity constructs the inverse map, and the counit identities give the two inverse relations. The trace of a commutator vanishes, so the normalization preserves the Lie bracket and restricts to the original inducing action wherever both scalar terms vanish.

**Scope.** This gives the rational compact representation and the infinitesimal twist on the inducing Lie algebra. The action of the ambient Lie algebra on the cotensor product, its identification with the classified standard module, and the tempered decomposition remain to be established.
