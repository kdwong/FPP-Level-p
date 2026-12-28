---
id: classical_fpp.rational_induced_projectivity
title: Projectivity of induction from the full compact Lie algebra
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_enveloping_exactness
- classical_fpp.rational_right_adjoints
- classical_fpp.algebraic_hc_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-rationalinductionlift
    locator: line 187, ClassicalFPP.RationalInduction.pairInduced_projective
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalInductionLift
  declarations:
  - ClassicalFPP.RationalInduction.exists_pairInducedLift
  - ClassicalFPP.RationalInduction.inducingLieIntertwines_of_colinear
  - ClassicalFPP.RationalInduction.pairInduced_hom_ext
  - ClassicalFPP.RationalInduction.pairInduced_projective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projectivity of induction from the full compact Lie algebra

**Statement.** Let $(\mathfrak a,H)$ and $(\mathfrak h,H)$ be compatible algebraic pairs with the same affine group $H$ and $\mathfrak h\subseteq\mathfrak a$. Assume that $\operatorname{Lie}(H)\to\mathfrak h$ is surjective. If $H$ is linearly reductive and $V$ is a finite-dimensional $(\mathfrak h,H)$-module, then $U(\mathfrak a)\otimes_{U(\mathfrak h)}V$ with its rational induced action is projective in the category of all algebraic $(\mathfrak a,H)$-modules. Here linear reductivity means that surjections of finite-dimensional rational $H$-modules admit rational sections.

**Proof plan.**

1. For an equivariant map $f$ on the inducing vectors into an algebraic $(\mathfrak a,H)$-module, send $u\otimes v$ to $u f(v)$. The smaller Lie algebra intertwining identity ensures that this map passes to the balanced quotient. Rational covariance of the enveloping action shows that the extension is colinear. The inducing vectors generate over $U(\mathfrak a)$, so the extension is unique.
2. A rational intertwining map on the inducing vectors intertwines the differentiated action of $\operatorname{Lie}(H)$. Surjectivity of $\operatorname{Lie}(H)\to\mathfrak h$ gives the intertwining identity for all of $\mathfrak h$.
3. For a surjection of algebraic pair modules, linear reductivity and finite-dimensionality of $V$ give a rational lift on $V$. Extend it by the first step. Uniqueness gives the required factorization in the category of algebraic pairs. $\square$

**Scope.** The projectivity theorem uses linear reductivity and the full compact Lie algebra. It applies to the relative exterior inducing modules under these hypotheses. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)
