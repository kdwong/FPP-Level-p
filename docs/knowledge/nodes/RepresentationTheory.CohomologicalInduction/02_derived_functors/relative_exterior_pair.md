---
id: classical_fpp.relative_exterior_pair
title: Algebraic pair action on the quotient exterior powers
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_lie_quotient
- classical_fpp.relative_pbw_balancing
- classical_fpp.rational_exterior_comodule
- classical_fpp.rational_point_separation
source:
  spans:
  - artifact: proof-classicalfpp-relativeexteriorpair
    locator: line 97, ClassicalFPP.LieCochain.relativeExteriorGKModule
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalTangent
  - ClassicalFPP.ExteriorTangent
  - ClassicalFPP.RelativeExteriorPair
  declarations:
  - ClassicalFPP.RationalComodule.tangent_component_mul
  - ClassicalFPP.RationalComodule.differential_exteriorPower
  - ClassicalFPP.LieCochain.exteriorAction_natural
  - ClassicalFPP.LieCochain.quotientAdjointComodule
  - ClassicalFPP.LieCochain.relativeExteriorGKModule
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic pair action on the quotient exterior powers

**Statement.** Let $\mathfrak h\subseteq\mathfrak a$ be an inclusion of finite-dimensional complex Lie algebras and let $H$ be an affine group acting rationally on both by Lie automorphisms. Assume that the inclusion is equivariant and that the differentiated adjoint action is the bracket with the image of $\operatorname{Lie}(H)$. If the complex points separate the coordinate algebra of $H$, then $\bigwedge^n(\mathfrak a/\mathfrak h)$ is an algebraic $(\mathfrak h,H)$-module. Its $\mathfrak h$-action is induced by the bracket on the quotient, and its $H$-action is the exterior power of the quotient coaction.

**Proof plan.**

1. Stability under all complex points gives a rational quotient coaction. The quotient projection intertwines the coactions and their differentiated actions.
2. Differentiation is taken at the counit of the coordinate algebra. The product rule at the counit gives, on an exterior product, the sum obtained by differentiating one exterior factor at a time. Applying this identity on the quotient gives agreement of the Lie algebra action with the differentiated compact action.
3. Each evaluated group action preserves the Lie bracket. The induced action on the exterior powers therefore intertwines the quotient Lie algebra actions. Separation by complex points gives the corresponding identity of coactions. $\square$

**Scope.** This gives the inducing modules for the terms of the standard relative resolution. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)
