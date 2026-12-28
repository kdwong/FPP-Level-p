---
id: classical_fpp.full_compact_projectivity
title: Projectivity for modules of a full compact pair
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_rational_splitting
- classical_fpp.lie_restriction_induction
source:
  spans:
  - artifact: proof-classicalfpp-compactfullprojectivity
    locator: line 49, ClassicalFPP.RationalInduction.pairInduced_projective_of_integral
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactFullProjectivity
  declarations:
  - ClassicalFPP.Representations.projective_of_full_compact_of_integral
  - ClassicalFPP.RationalInduction.pairInduced_projective_of_integral
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projectivity for modules of a full compact pair

**Lemma.** Let $(\mathfrak m,M)$ be an algebraic pair whose tangent map $\operatorname{Lie}(M)\to\mathfrak m$ is surjective. Suppose that the coordinate Hopf algebra of $M$ is separated by complex points and admits a normalized left integral. Every algebraic $(\mathfrak m,M)$-module is projective. For a compatible inclusion $(\mathfrak m,M)\subseteq(\mathfrak a,M)$ satisfying the differentiated adjoint action identity, enveloping induction carries every algebraic $(\mathfrak m,M)$-module to a projective $(\mathfrak a,M)$-module.

**Proof.** An epimorphism of algebraic pair modules is surjective on the underlying vector spaces. Averaging gives a colinear section. Surjectivity of the tangent map makes this section $\mathfrak m$-equivariant. Thus every epimorphism splits and every object is projective. Lie restriction preserves epimorphisms, so its left adjoint, enveloping induction, preserves projective objects. $\square$
