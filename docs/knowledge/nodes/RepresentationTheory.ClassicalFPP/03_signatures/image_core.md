---
id: classical_fpp.image_core
title: Compact multiplicity in the image of an intertwiner
kind: lemma
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses: []
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 19, Theorem 3.12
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
  verdict: Lean proves the equivalence for arbitrary fields and monoids without finiteness hypotheses. Finite multiplicity makes its dimension the numerical rank in equation (2.3).
---

# Compact multiplicity in the image of an intertwiner

**Statement.** Let $K$ be a monoid, let $\tau,V,W$ be representations over a field $k$, and let $q:V\to W$ be an intertwiner. If $V$ is completely reducible, composition with $\mathrm{im}\,q\hookrightarrow W$ gives a $k$-linear isomorphism
```math
\mathrm{Hom}_K(\tau,\mathrm{im}\,q)
\ \xrightarrow{\ \sim\ }
\ \mathrm{im}\!\left(\mathrm{Hom}_K(\tau,V)
\xrightarrow{\,f\mapsto q\circ f\,}\,\mathrm{Hom}_K(\tau,W)\right).
```

**Proof plan.**

1. Choose a $K$-stable complement of $\ker q$. Its restriction to $\mathrm{im}\,q$ is an isomorphism, whose inverse gives an equivariant section. Every equivariant map from $\tau$ to $\mathrm{im}\,q$ therefore lifts; inclusion into $W$ identifies its multiplicity space with the image of postcomposition.

**Scope.** Lean proves the equivalence for arbitrary fields and monoids without finiteness hypotheses. Finite multiplicity makes its dimension the numerical rank in equation (2.3).

Verified declarations in [Image.lean](https://github.com/kdwong/FPP-Level-p/blob/main/lean/ClassicalFPP/Image.lean). `ClassicalFPP.imageMultiplicityEquivOfLift`, `ClassicalFPP.imageMultiplicityEquivOfSemisimple`.
