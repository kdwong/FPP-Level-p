---
id: classical_fpp.bernstein_compact_evaluation
title: Equivariant maps out of derived Bernstein modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.left_cohomological_induction
- classical_fpp.bernstein_restriction_action
- classical_fpp.compact_rational_splitting
- classical_fpp.rational_point_separation
source:
  spans:
  - artifact: proof-classicalfpp-bernsteincompactderived
    locator: line 56, ClassicalFPP.PairHecke.bernsteinCompactHomIsoExt
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LinearYonedaHomology
  - ClassicalFPP.CompactInjectives
  - ClassicalFPP.BernsteinCompactEvaluation
  - ClassicalFPP.BernsteinCompactDerived
  declarations:
  - ClassicalFPP.linearYonedaHomologyIso
  - ClassicalFPP.Representations.injective_of_full_compact
  - ClassicalFPP.PairHecke.bernsteinDerivedHomIsoCochain
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoCochain
  - ClassicalFPP.PairHecke.bernsteinDerivedFiniteHomIso
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoExt
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Equivariant maps out of derived Bernstein modules

**Statement.** Let $\Pi$ be algebraic Bernstein induction at fixed Lie algebra. Let $V$ be a module of the smaller pair, $J_\bullet\to V$ a projective resolution, and $T$ an injective module of the larger pair. For each $n\ge 0$ there is a complex linear isomorphism
$$
\operatorname{Hom}\bigl(L_n\Pi(V),T\bigr)
\cong H^n\bigl(\operatorname{Hom}(\Pi J_\bullet,T)\bigr).
$$
Both Hom spaces consist of morphisms of the larger pair, and the cochain differential is precomposition with the chain differential of $\Pi J_\bullet$. If the compact differential of the larger pair is surjective, its complex points separate its coordinate algebra, and its coordinate algebra admits a normalized left integral, the isomorphism holds for every $T$. For finite-dimensional $T$, finite-target reciprocity gives the further isomorphism
$$
\operatorname{Hom}_{(\mathfrak k,K)}(L_n\Pi(V),T)\cong
\operatorname{Ext}^n_{(\mathfrak k,H)}(V,\operatorname{Res}T).
$$

**Proof plan.**

1. The functor $\operatorname{Hom}(-,T)$ is contravariant exact by injectivity, so it carries homology of $\Pi J_\bullet$ to the cohomology displayed above.

2. Under the compact hypotheses, normalized averaging splits every cokernel projection by a colinear section. Colinearity implies equivariance for the full Lie algebra by surjectivity of the compact differential. The complement of the resulting section takes values in the kernel of the cokernel projection. Hence every monomorphism has a retraction and every target is injective.

3. Apply finite-target reciprocity in each degree of the Hom complex. Naturality in the inducing module gives compatibility with the cochain differential, and the projective resolution computes Ext into the restricted target. $\square$

**Scope.** This compares maps from derived Bernstein modules with a cochain complex on a projective resolution. The computation by relative Lie algebra chains requires a further comparison. [Januszewski, §§1.4.2, 2.2](https://arxiv.org/pdf/1604.04253)
