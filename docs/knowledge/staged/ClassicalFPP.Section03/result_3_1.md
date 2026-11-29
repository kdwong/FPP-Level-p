---
id: classical_fpp.result_3_1
title: External theorem 3.1 — Fundamental and semi-spherical unitary modules
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.unitary
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 7, External theorem 3.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: These are external unitary-group results. A use of (U3) must specify the semi-spherical component and the
    source lowest type. An undirected nonunitarity assertion cannot substitute for either directional claim.
---

# Fundamental and semi-spherical unitary modules

**Statement.** For a Hermitian $U(r,s)$-module of real infinitesimal character use the following three results. (U1) A fundamental module, whose consecutive block contents differ by at most one, has both signs up to level $\mathfrak p$ if its signed spectrum has a consecutive gap of length greater than one. (U2) A single rectangular block centered in such a gap has opposite-sign first-level witnesses in both unitary directions. (U3) Let a semi-spherical component end in a block crossing above $(\ell,h)$ with $h-\ell>1$ and every component content at most $\ell$. For the specified lowest weight $(a^r\mid b_1^{s_1},\ldots,b_t^{s_t})$, $b_1>\cdots>b_t$, its positive normalization has a negative vector on a type raising the first first-row coordinate and lowering the last coordinate of some displayed second-row plateau. Interchanging the rows yields the reversed orientation.

**Proof plan.**

1. Identify the signed block parameters and the actual compact isotypic spaces with those of Wong, Theorems 5.2 and 5.8. Use the two explicit rectangular witnesses following [Remark 5.4](https://arxiv.org/abs/2210.08684).
2. For (U3) verify the component definition and terminal orientation of Wong, [Definition 5.6](https://arxiv.org/abs/2210.08684) and diagram (5.5). In the stated compact character row, tensoring with the standard representation has a unique possible raise. Tensoring the other row by its dual defining representation lowers an end of a plateau.

**Verification required.** These are external unitary-group results. A use of (U3) must specify the semi-spherical component and the source lowest type. An undirected nonunitarity assertion cannot substitute for either directional claim.

**Direct dependencies.** [[node:classical_fpp.unitary|Directional signatures for unitary groups]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Named external input · `ClassicalFPP.unitary_group_directional_signature_inputs`. The Lean proof is outstanding.

Manuscript pp. 7. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-1).
