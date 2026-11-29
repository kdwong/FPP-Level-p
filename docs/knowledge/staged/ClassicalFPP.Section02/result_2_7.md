---
id: classical_fpp.result_2_7
title: Lemma 2.7 — Reordering on specified compact multiplicity spaces
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.result_2_6
- classical_fpp.forms
- classical_fpp.image
- classical_fpp.standard
- classical_fpp.matrix
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 5, Lemma 2.7
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: For a nonsorted presentation the comparison of normalized forms and their radicals on the specified spaces
    must be justified. Invertibility on the source type by itself does not identify the quotient on $\tau$.
---

# Reordering on specified compact multiplicity spaces

**Statement.** Let $R$ be a product of simple intertwiners sorting the real inducing exponents. Suppose every sorting factor and its inverse is regular and invertible on $U$ and $\tau$, including equal exponents. Normalize on the common multiplicity-one lowest type $U$, and assume compatibility at equality with its selected tempered summand. The multiplicity and signature of $\tau$ in the irreducible constituent containing $U$ are preserved.

**Proof plan.**

1. On an open ordering chamber compare the normalized invariant forms by congruence, $H'=R^*HR$, on the relevant compact multiplicities. Identify the radicals with the kernels of the maps to the corresponding irreducible constituents.
2. Use regularity of the restricted operators in both directions to specialize the identity on the selected summand at each equality. The congruence descends to an isometry modulo radicals.
3. Compose these identifications through all exchanges; simultaneous equalities require compatibility for the entire selected tempered datum.

**Verification required.** For a nonsorted presentation the comparison of normalized forms and their radicals on the specified spaces must be justified. Invertibility on the source type by itself does not identify the quotient on $\tau$.

**Direct dependencies.** [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.image|The image of the normalized long intertwiner]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.matrix|Constant rank and Hermitian inertia]].

Proposed declaration · `ClassicalFPP.reorder_preserves_selected_signature`. The Lean proof is outstanding.

Manuscript pp. 5. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-7).
