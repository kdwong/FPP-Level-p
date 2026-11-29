---
id: classical_fpp.result_3_5
title: Lemma 3.5 — Separation of high and low spectra
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_1
- classical_fpp.result_3_3
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 9, Lemma 3.5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Both transfer hypotheses are assumptions of the lemma. Each real form must prove them at its compact boundaries
    and must separately bound any exceptional block.
---

# Separation of high and low spectra

**Statement.** Adjoin zero to the positive block contents and form maximal chains with adjacent differences at most one. Let $C$ contain zero. Suppose $(\ell,h)$ is an absolute gap with $0\le\ell<h-1$, $h$ occurs, and the form is positive on $X_{\le\mathfrak p}$. If both unitary directions transfer on every chain disjoint from $C$, each such chain has all signed coordinates $\ge h$ or all absolute coordinates $\le\ell$. On $C$ allow exceptional positive blocks whose upper endpoints are $\le\ell$. Assume the witnesses of [[node:classical_fpp.result_3_3|Proposition 3.3]] transfer for a center in the gap, and, after all centers are known to be $\le\ell$, for each nonexceptional block reaching $h$. Then every positive block of $C$ has all absolute coordinates $\le\ell$.

**Proof plan.**

1. By (U1), each chain disjoint from $C$ has consecutive signed spectral differences at most one. Its spectrum therefore lies in one of $(-\infty,-h]$, $[-\ell,\ell]$, $[h,\infty)$. The positive block mean excludes the first interval.
2. By [[node:classical_fpp.result_3_3|Proposition 3.3]](1), no center of $C$ lies in the gap. Its chain from zero cannot cross a gap of length greater than one, so its centers are $\le\ell$. Apply [[node:classical_fpp.result_3_3|Proposition 3.3]](2) to exclude a high upper endpoint on a nonexceptional block.
3. Use $|\gamma-x_i|\le\gamma+x_i$ for positive center $\gamma$. If the residual spectrum is also low, some other chain contains $h$; comparing the block means orders all high chains before the low chains.

**Verification required.** Both transfer hypotheses are assumptions of the lemma. Each real form must prove them at its compact boundaries and must separately bound any exceptional block.

**Direct dependencies.** [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.positive_first_level_separates_spectral_chains`. The Lean proof is outstanding.

Manuscript pp. 9. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-5).
