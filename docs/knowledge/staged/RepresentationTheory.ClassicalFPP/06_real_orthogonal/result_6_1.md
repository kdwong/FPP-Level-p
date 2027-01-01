---
id: classical_fpp.result_6_1
title: Lemma 6.1 — Orthogonal contents and strict boundaries
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 38, Lemma 6.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSixLemma61
  declarations:
  - ClassicalFPP.SectionSix.lemma61_contents
---

# 6.1 — Orthogonal contents and strict boundaries

**Statement.** Put
```math
d(B)=B-(\epsilon+\delta)/2-n_<(B)-t(B)/2,\qquad c(B)=\max(0,d(B)).
```
Then $c(B)$ is the content of $B$. The additional real coordinate when both dimensions are odd has content zero. On a positive interval the data agree with unitary data up to a common twist. A difference of contents greater than one gives a strict inequality between adjacent entries of the same compact row.

**Proof.** Average at double sites and impose the last chamber inequality in type D. Restoring the compact shifts gives the common twist. Comparing neighbouring sites gives strictness, including the terminal cases. See pp. 38–39. $\square$

## Lean verification

Supporting results address the chamber projection, the common twist and the terminal inequalities. The catalogue distinguishes them from the full group assertion.

[`lemma61_contents`](../../../../../lean/ClassicalFPP/SectionSixLemma61.lean#L35)
