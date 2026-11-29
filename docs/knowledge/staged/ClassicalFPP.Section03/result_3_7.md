---
id: classical_fpp.result_3_7
title: Lemma 3.7 — A terminal violation with only unitary blocks
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_1
- classical_fpp.roots
- classical_fpp.cohom
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 10, Lemma 3.7
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: In type D there must be two distinct indices for the terminal estimate. A zero coordinate is treated separately
    by the relevant family theorem.
---

# A terminal violation with only unitary blocks

**Statement.** Assume all blocks are positive unitary blocks, all absolute infinitesimal-character coordinates are nonzero, and (U1) transfers on every maximal chain. If $X_{\le\mathfrak p}$ is positive and the terminal bound fails in type B or D, then $X$ is induced in the good range from the Levi consisting of the single unitary factor.

**Proof plan.**

1. If a chain contains both signs, take adjacent signed coordinates $-u<0<v$. In type B their difference is at least $2a_n$; in type D the two positions are distinct and their sum is at least $a_{n-1}+a_n$, for decreasing absolute coordinates $(a_i)$. Under the terminal violation this contradicts (U1).
2. A positive block mean then forces all coordinates of every chain to be positive. All off-Levi sum roots, and all off-Levi short roots in type B, pair strictly positively. Identify the nonzero induced module with the selected constituent by induction in stages and good-range irreducibility. Its shifted root pairings also satisfy the weakly good inequalities.

**Verification required.** In type D there must be two distinct indices for the terminal estimate. A zero coordinate is treated separately by the relevant family theorem.

**Direct dependencies.** [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.terminal_violation_all_positive_blocks_good_range`. The Lean proof is outstanding.

Manuscript pp. 10. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-7).
