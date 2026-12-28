---
id: classical_fpp.compact_points_integral
title: Normalized integration and linear reductivity from compact points
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_rational_splitting
source:
  spans:
  - artifact: proof-classicalfpp-compacthopfintegral
    locator: line 117, ClassicalFPP.CompactHecke.isLinearlyReductive_of_compactPoints
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHopfIntegral
  declarations:
  - ClassicalFPP.CompactHecke.compactIntegral
  - ClassicalFPP.CompactHecke.compactIntegral_one
  - ClassicalFPP.CompactHecke.compactIntegral_isLeftIntegral
  - ClassicalFPP.CompactHecke.isLinearlyReductive_of_compactPoints
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized integration and linear reductivity from compact points

**Statement.** Let $B$ be a commutative complex Hopf algebra, let $K$ be a compact Hausdorff topological group, and let $\varepsilon:K\to\operatorname{Hom}_{\mathbb C\text{-alg}}(B,\mathbb C)$ be a group homomorphism. Suppose every coordinate function $k\mapsto\varepsilon(k)(b)$ is continuous and these evaluations separate $B$. Integration against normalized Haar measure defines a normalized left Hopf integral on $B$. Consequently $B$ is linearly reductive: every surjective map of finite-dimensional rational representations admits a rational section.

**Proof plan.**

1. Define the integral of each continuous coordinate function. Haar invariance gives invariance under translations by $K$. Separation by $\varepsilon(K)$ identifies the resulting tensor identity with the left Hopf integral identity.
2. Apply the previously verified splitting theorem for normalized Hopf integrals. $\square$

**Scope.** The group $K$ need not be connected. Continuity and separation remain to be established for each concrete compact coordinate algebra used in the manuscript.
