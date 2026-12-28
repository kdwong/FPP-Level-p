---
id: classical_fpp.exterior_trace_differential
title: The determinant action in complementary exterior degrees
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.exterior_action_product
- classical_fpp.complementary_exterior_duality
- classical_fpp.relative_lie_cohomology
source:
  spans:
  - artifact: proof-classicalfpp-exteriorcochainduality
    locator: line 21, ClassicalFPP.LieCochain.volumeCochain_action
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExteriorTraceDifferential
  - ClassicalFPP.ExteriorCochainDuality
  declarations:
  - ClassicalFPP.LieCochain.determinantCoefficientAction
  - ClassicalFPP.LieCochain.differential_insert_top_trace
  - ClassicalFPP.LieCochain.differential_top_trace
  - ClassicalFPP.LieCochain.volumeCochain_action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The determinant action in complementary exterior degrees

**Statement.** Let $W$ be a complex vector space of dimension $m\ge 1$ with a skew bilinear bracket $b$. For $x\in W$, write $D_x(y)=b(x,y)$ and let $x$ act on the coefficient line by the scalar $\operatorname{tr}(D_x)$. Then the Chevalley–Eilenberg differential associated with $b$ and this coefficient action vanishes from degree $m-1$ to degree $m$. The assertion uses the formula for the differential with a skew bracket, so it also applies to the bracket on a chosen complement obtained by projection. In complementary degrees the pairing given by exterior multiplication and evaluation against a top form intertwines infinitesimal actions when the chain coefficient action is twisted by the dual determinant.

**Proof plan.**

1. Let $\omega$ be a top cochain. Its differential has degree $m+1$ and vanishes by alternation. The algebraic Cartan formula gives $d(\iota_x\omega)=\mathcal L_x\omega$. The coefficient contribution to $\mathcal L_x\omega$ is $\operatorname{tr}(D_x)\omega$. The action of $D_x$ on the arguments of a top cochain gives the same scalar, and the two terms cancel. For any fixed nonzero $\omega$, complementary exterior duality identifies $W$ with the space of cochains of degree $m-1$ by $x\mapsto \iota_x\omega$. Thus the differential vanishes on the entire degree.
2. The exterior action is a derivation of the exterior product. On its top degree it acts by the trace, which gives the negative trace term on the chain coefficient under the dual determinant twist. $\square$

**Scope.** This is the determinant cancellation in the complementary-degree comparison. The general boundary and differential identity requires the corresponding calculation in every exterior degree. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
