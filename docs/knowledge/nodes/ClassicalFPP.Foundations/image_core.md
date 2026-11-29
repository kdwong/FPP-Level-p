---
id: classical_fpp.image_core
title: Compact multiplicity in the image of an intertwiner
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 5–6
lean:
  repository: fpp
  modules:
  - ClassicalFPP.Image
  declarations:
  - ClassicalFPP.imageMultiplicityEquivOfLift
  - ClassicalFPP.imageMultiplicityEquivOfSemisimple
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Lean proves the equivalence for arbitrary fields and monoids without finiteness hypotheses. Finite multiplicity
    makes its dimension the numerical rank in equation (2.3).
---

# Compact multiplicity in the image of an intertwiner

**Statement.** Let $k$ be a field, $K$ a monoid, $\tau,V,W$ representations over $k$, and $q:V\to W$ an intertwiner. If $V$ is completely reducible, postcomposition induces a linear equivalence $\operatorname{Hom}_K(\tau,\operatorname{im}q)\simeq\operatorname{im}(\operatorname{Hom}_K(\tau,V)\xrightarrow{q\circ-}\operatorname{Hom}_K(\tau,W))$.

**Proof plan.**

1. Choose a $K$-stable complement of $\ker q$. Its restriction to $\operatorname{im}q$ is an isomorphism, whose inverse gives an equivariant section. Every equivariant map from $\tau$ to $\operatorname{im}q$ therefore lifts; inclusion into $W$ identifies its multiplicity space with the image of postcomposition.

**Scope.** Lean proves the equivalence for arbitrary fields and monoids without finiteness hypotheses. Finite multiplicity makes its dimension the numerical rank in equation (2.3).

Verified declarations in [Image.lean](https://github.com/kdwong/FPP-Level-p/blob/main/lean/ClassicalFPP/Image.lean). `ClassicalFPP.imageMultiplicityEquivOfLift`, `ClassicalFPP.imageMultiplicityEquivOfSemisimple`.
