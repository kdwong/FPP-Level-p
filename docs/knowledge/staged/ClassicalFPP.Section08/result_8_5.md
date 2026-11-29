---
id: classical_fpp.result_8_5
title: Theorem 8.5 — First-level signatures for real orthogonal groups
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.result_8_1
- classical_fpp.result_8_2
- classical_fpp.result_8_3
- classical_fpp.result_8_4
- classical_fpp.result_3_5
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.covering
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 27–28, Theorem 8.5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Keep zero-content residual lines with their actual exponents. Prove that each use of 8.4 has a nonempty
    moving set and retains the mandatory zero in odd split rank.
---

# First-level signatures for real orthogonal groups

**Statement.** For $\mathrm{SO}_0(P,Q)$, $P,Q\ge1$, $P+Q\ge3$, and for a nongenuine representation of its connected spin cover, every irreducible Hermitian Harish–Chandra module of real infinitesimal character outside the fundamental parallelepiped which has no proper weakly good realization has both signs at level $\mathfrak p$.

**Proof plan.**

1. At a gap $(\ell,h)$ of length greater than one, positivity and directional transfer force a proper good-range cut or a residual real line above the gap. The first alternative realizes the selected module in the weakly good range and is excluded. Choose all high lines in the second alternative. A low plane satisfies $y_a+(l_a-1)/2\le\ell$, so every high line meets the strict line–plane threshold in 8.4.
2. In odd–odd signature a real Hermitian dominant infinitesimal character has last signed coordinate zero. In even–even signature a terminal violation with no zero forces $d=0$ if a zero tail remains. In mixed parity treat content $1/2$ first; otherwise the remaining zero block has $d=1$ and no discrete-series plane. Apply 8.4 or the positive-chain good-range cut as appropriate. Inflate a nongenuine representation through the central quotient.

**Verification required.** Keep zero-content residual lines with their actual exponents. Prove that each use of 8.4 has a nonempty moving set and retains the mandatory zero in odd split rank.

**Direct dependencies.** [[node:classical_fpp.result_8_1|Lemma 8.1]], [[node:classical_fpp.result_8_2|Proposition 8.2]], [[node:classical_fpp.result_8_3|Lemma 8.3]], [[node:classical_fpp.result_8_4|Proposition 8.4]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.covering|Descent of modules under a finite central covering]].

Proposed declaration · `ClassicalFPP.orthogonalFirstLevelIndefinite`. The Lean proof is outstanding.

Manuscript pp. 27–28. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/08.md#result-8-5).
