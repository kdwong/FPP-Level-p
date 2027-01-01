---
id: classical_fpp.main_statement
title: The Lean proposition for Theorem 1.1
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.hc_module_def
- classical_fpp.real_parameter_def
- classical_fpp.weakly_good_def
- classical_fpp.rational_level_def
- classical_fpp.first_level_core
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 2, Theorem 1.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.MainStatement
  declarations:
  - ClassicalFPP.FirstLevelIndefinitenessStatement
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The proposition in Lean

**Definition.** For the given Cartan and compact weight data, let $`X`$ be an irreducible Hermitian module with real dominant infinitesimal character $`\Lambda`$ and invariant nondegenerate Hermitian form $`B`$. Denote the set of simple roots by $`\Pi`$ and the [first noncompact level](../../../paper/02.md#L12) by $`X_{\leq\mathfrak p}`$. If $`X`$ has no proper weakly good realization, the first-level assertion is the implication

```math
\max_{\alpha\in\Pi}\langle\Lambda,\alpha^\vee\rangle>1
\quad\Longrightarrow\quad
\exists\,v,w\in X_{\leq\mathfrak p},\qquad B(v,v)>0>B(w,w).
```

**Scope.** The [proof of Theorem 1.1](result_1_1.md) for the classical groups uses the [eighteen external results and three hypotheses of §7](../../../paper/dependence.md). The [statement in terms of left induction](../../../../../lean/AlgebraicFPP/LeftMain.lean#L25) specifies the parabolic exclusion.
