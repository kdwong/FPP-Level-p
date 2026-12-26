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
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic
  - ClassicalFPP.ProperThetaStableParabolic.determinantCharacter_groupLike
  - ClassicalFPP.ProperThetaStableParabolic.IsCohomologicallyInduced
  - ClassicalFPP.HarishChandraAction.HasProperGoodRangeRealization.weaklyGood
  - ClassicalFPP.HarishChandraAction.HasProperWeaklyGoodRangeRealization
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The proper weakly good realization predicate

**Statement.** Require a proper $\theta$-stable parabolic, an irreducible Levi Harish–Chandra module of infinitesimal parameter $\lambda_Z$, and a realization of the specified module by normalized cohomological induction in degree $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. Require $\operatorname{Re}\langle\lambda_Z+\rho(\mathfrak u),\beta^\vee\rangle\ge 0$ for each nilradical root $\beta$.

**Proof plan.**

1. Use inflation with the nilradical determinant twist, followed by algebraic coinduction and the derived Zuckerman relation. The existing range implication sends a good-range realization to a weakly good one.

**Scope.** Lean checks the realization predicates and proves the implication from good to weakly good. Nonvanishing, irreducibility and induction in stages remain in the supporting theory.
