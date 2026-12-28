---
id: classical_fpp.zuckerman_derived_hom
title: Equivariant maps into derived Zuckerman modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_restriction_zuckerman
- classical_fpp.algebraic_injective_resolutions
- classical_fpp.right_cohomological_induction
source:
  spans:
  - artifact: proof-classicalfpp-rightderivedprojection
    locator: line 35, ClassicalFPP.homologyComparisonIso_naturality
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactRestrictionFunctor
  - ClassicalFPP.ZuckermanDerived
  - ClassicalFPP.HomologyComparisonNaturality
  - ClassicalFPP.RightDerivedProjection
  declarations:
  - ClassicalFPP.Representations.zuckermanHomIso
  - ClassicalFPP.Representations.zuckermanHomIso_precomp
  - ClassicalFPP.Representations.zuckermanDerivedHomIso
  - ClassicalFPP.Representations.zuckermanDerivedHomIso_precomp
  - ClassicalFPP.Representations.zuckermanDerivedHomIso_naturality
  - ClassicalFPP.homologyComparisonIso_map
  - ClassicalFPP.homologyComparisonIso_naturality
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Equivariant maps into derived Zuckerman modules

**Statement.** Let $\operatorname{Res}$ be restriction from $(\mathfrak a,K)$ to $(\mathfrak a,H)$ along a homomorphism of algebraic compact groups compatible with the actions on $\mathfrak a$. Let $\Gamma$ be its right adjoint. If $T$ is projective as an $(\mathfrak a,K)$-module and $V\to I^\bullet$ is an injective resolution as an $(\mathfrak a,H)$-module, then there is a complex linear isomorphism
$$
\operatorname{Hom}_{(\mathfrak a,K)}\!\left(T,R^n\Gamma(V)\right)
\cong H^n\operatorname{Hom}_{(\mathfrak a,H)}\!\left(\operatorname{Res}T,I^\bullet\right).
$$

**Proof plan.**

1. By the Zuckerman adjunction, the two functors of equivariant maps are naturally isomorphic. The inverse adjunction map is linear because it is restriction followed by composition with the counit. For every morphism of source modules, precomposition commutes with this isomorphism by the naturality of the adjunction in its first variable.
2. Since $T$ is projective, equivariant Hom from $T$ is exact and commutes with cohomology. Apply the adjunction in each degree of the injective resolution. Taking cohomology of the degreewise commutative square gives naturality in the projective source for the prescribed resolution. $\square$

**Scope.** The isomorphism computes evaluation of the right derived functor using a chosen injective resolution. Comparing this computation with the relative complexes for the compact pairs requires a further argument. [Januszewski, §§1.4.4, 2.2](https://arxiv.org/pdf/1604.04253)
