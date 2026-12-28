---
id: classical_fpp.induced_pair_coinvariants
title: Coinvariants of enveloping induced pair modules
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.lie_restriction_induction
- classical_fpp.pair_coinvariant_adjunction
source:
  spans:
  - artifact: proof-classicalfpp-lieinductioncoinvariants
    locator: line 44, ClassicalFPP.RationalInduction.lieInductionCoinvariantIso_generator
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LieInductionCoinvariants
  declarations:
  - ClassicalFPP.RationalInduction.lieInductionCoinvariantIso
  - ClassicalFPP.RationalInduction.lieInductionCoinvariantIso_generator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Coinvariants of enveloping induced pair modules

**Lemma.** Let $(\mathfrak h,H)\subseteq(\mathfrak g,H)$ be compatible algebraic pairs at fixed compact group. For an algebraic $(\mathfrak h,H)$-module $Z$ there is an isomorphism
$$
\left(\operatorname{Ind}_{\mathfrak h}^{\mathfrak g}Z\right)_{(\mathfrak g,H)}\simeq Z_{(\mathfrak h,H)}
$$
natural in $Z$. It sends the class of the inducing vector $[1\otimes z]$ to the coinvariant class of $z$.

**Proof.** Both functors are left adjoint to the trivial coefficient functor on $(\mathfrak h,H)$. For the first functor, compose the induction and coinvariant adjunctions and observe that Lie restriction preserves the trivial coefficient functor. Uniqueness of left adjoints gives the isomorphism. Compatibility of the adjunction units gives the formula on the inducing vectors. $\square$
