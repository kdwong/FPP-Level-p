---
id: classical_fpp.weakly_good_def
title: The proper weakly good realization predicate
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.algebraic_cohomology_def
- classical_fpp.real_parameter_def
- classical_fpp.weak_range_core
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 2–4, Theorem 1.1 and the range inequalities following Theorem 2.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.WeaklyGoodRealization
  - AlgebraicFPP.HCRealization
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic
  - ClassicalFPP.ProperThetaStableParabolic.determinantCharacter_groupLike
  - ClassicalFPP.ProperThetaStableParabolic.IsCohomologicallyInduced
  - ClassicalFPP.ABPTV.HasProperGoodRangeRealization.weaklyGood
  - ClassicalFPP.ABPTV.HasProperWeaklyGoodRangeRealization
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The proper weakly good realization predicate

**Definition.** Let $X$ be a Harish–Chandra module. A proper weakly good realization of $X$ consists of a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l+\mathfrak u$, an irreducible Levi Harish–Chandra module $Z$ with infinitesimal parameter $\lambda_Z$, and an isomorphism $X\simeq R^S_{\mathfrak q}(Z)$, where $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$, such that
$$
\operatorname{Re}\langle\lambda_Z+\rho(\mathfrak u),\beta^\vee\rangle\geq 0
\qquad\text{for every root }\beta\text{ of }\mathfrak u.
$$
Here $\rho(\mathfrak u)$ is the half-sum of the roots of $\mathfrak u$. The functor $R^S_{\mathfrak q}$ is the $S$-th right derived Zuckerman functor applied to algebraic coinduction of the inflated Levi module twisted by the determinant of the nilradical. The realization is in the good range if every displayed inequality is strict.

**Lemma.** Every proper good-range realization is a proper weakly good realization.

**Proof.** Retain the same parabolic, Levi module, infinitesimal parameter and isomorphism. For each nilradical root $\beta$, the real part of the shifted pairing with $\beta^\vee$ is positive by hypothesis, hence nonnegative. This proves all the weak inequalities. $\square$
