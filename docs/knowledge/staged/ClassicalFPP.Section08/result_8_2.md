---
id: classical_fpp.result_8_2
title: Proposition 8.2 — Integral directional transfer
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.result_8_1
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.bottom
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 24–25, Proposition 8.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Check the absent-row case and the unchanged constituent in an odd defining tensor product whenever it is
    used.
---

# Integral directional transfer

**Statement.** For integral orthogonal compact rows, every configuration of positive blocks in [[node:classical_fpp.result_3_3|Proposition 3.3]] admitting its prescribed directional witness admits such a witness at ambient level $\mathfrak p$. At a terminal zero in an odd row with positive content, a witness can be chosen which increases that row.

**Proof plan.**

1. Use the defining-representation tensor rule and the strict outer boundaries. Identify the only positive-content terminal odd zero as a single site $1$ of content $1/2$ in mixed parity.
2. For a balanced alternating block use its inward direction. For a crossing block raise the odd row and extend only toward larger contents. At a zero-content interface, equal compact entries have upper content at most $1/2$ in mixed parity. Apply bottom-layer signature transfer to the selected constituent.

**Verification required.** Check the absent-row case and the unchanged constituent in an odd defining tensor product whenever it is used.

**Direct dependencies.** [[node:classical_fpp.result_8_1|Lemma 8.1]], [[node:classical_fpp.result_3_2|Lemma 3.2]], [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.orthogonalIntegralDirectionalTransfer`. The Lean proof is outstanding.

Manuscript pp. 24–25. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/08.md#result-8-2).
