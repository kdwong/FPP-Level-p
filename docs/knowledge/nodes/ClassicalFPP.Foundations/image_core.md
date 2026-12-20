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
  - artifact: classical-fpp-revised
    locator: pp. 7–8, Theorem 3.12, the selected image and its compact multiplicity in (3.4)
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

**Statement.** Let $K$ be a monoid, let $\tau,V,W$ be representations over a field $k$, and let $q:V\to W$ be an intertwiner. If $V$ is completely reducible, composition with $\operatorname{im}q\hookrightarrow W$ gives a $k$-linear isomorphism
$$
\operatorname{Hom}_K(\tau,\operatorname{im}q)
\ \xrightarrow{\ \sim\ }\
\operatorname{im}\!\left(\operatorname{Hom}_K(\tau,V)
\xrightarrow{\,f\mapsto q\circ f\,}\operatorname{Hom}_K(\tau,W)\right).
$$

**Proof plan.**

1. Choose a $K$-stable complement of $\ker q$. Its restriction to $\operatorname{im}q$ is an isomorphism, whose inverse gives an equivariant section. Every equivariant map from $\tau$ to $\operatorname{im}q$ therefore lifts; inclusion into $W$ identifies its multiplicity space with the image of postcomposition.

**Scope.** Lean proves the equivalence for arbitrary fields and monoids without finiteness hypotheses. Finite multiplicity makes its dimension the numerical rank in equation (2.3).

Verified declarations in [Image.lean](https://github.com/kdwong/FPP-Level-p/blob/main/lean/ClassicalFPP/Image.lean). `ClassicalFPP.imageMultiplicityEquivOfLift`, `ClassicalFPP.imageMultiplicityEquivOfSemisimple`.
