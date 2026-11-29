---
id: classical_fpp.result_a_1
title: Corollary A.1 — Spherical orthogonal modules in type B
kind: theorem
status: staged
primary_topic: ClassicalFPP.AppendixA
topics:
- ClassicalFPP.AppendixA
uses:
- classical_fpp.result_8_3
- classical_fpp.result_8_4
- classical_fpp.result_2_1
- classical_fpp.roots
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 39, Corollary A.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Check $q=1$ and $m=0$, and identify the negative local type with a constituent of the actual ambient isotropy
    representation.
---

# Spherical orthogonal modules in type B

**Statement.** For $q\ge1$ and $m\ge0$, let $J$ be a spherical irreducible module for $\mathrm{SO}_0(q+2m+1,q)$ with real infinitesimal character outside the fundamental parallelepiped. Its invariant form, positive on the fixed line, has a negative vector on a constituent of $\mathfrak p$. The assertion also applies to modules admitting a proper weakly good realization.

**Proof plan.**

1. The residual group is the whole group, $U=\mathbf1$, $d=2m+1$, and the coordinates are $x_1\ge\cdots\ge x_q\ge0$ together with $1/2,3/2,\ldots,m-1/2$. For an ordinary gap the fixed string is low. Each high line has $x_i>m+1/2$, every moving–fixed difference exceeds one, and moving sums exceed one.
2. At a terminal violation the fixed string is empty and all $x_i>1/2$. Apply 8.4 with every line moving in this case and with just the high lines moving in the ordinary-gap case.

**Verification required.** Check $q=1$ and $m=0$, and identify the negative local type with a constituent of the actual ambient isotropy representation.

**Direct dependencies.** [[node:classical_fpp.result_8_3|Lemma 8.3]], [[node:classical_fpp.result_8_4|Proposition 8.4]], [[node:classical_fpp.result_2_1|Lemma 2.1]], [[node:classical_fpp.roots|The classical root inequalities]].

Proposed declaration · `ClassicalFPP.sphericalTypeBNegativeOnIsotropy`. The Lean proof is outstanding.

Manuscript pp. 39. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/A.md#result-a-1).
