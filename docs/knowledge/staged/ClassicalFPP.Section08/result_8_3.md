---
id: classical_fpp.result_8_3
title: Lemma 8.3 — Integral residual inducing data
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.result_8_1
- classical_fpp.standard
- classical_fpp.bottom
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 25–26, Lemma 8.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Construct the signed middle-degree vectors and prove that the extremal plane weight leaves exactly the
    claimed exterior-column multiplicity.
---

# Integral residual inducing data

**Statement.** Let $u,v$ be the lengths of the terminal zero strings, with $2u+\epsilon\ge 2v+\delta$. Retain the first zero string and the $s$ second-row sites at most $2u+\epsilon-1$. Put $c=2s+\delta$, $d=2u+\epsilon-c$, and $\sigma=|\epsilon-\delta|$. The retained complete blocks define $\mathrm{SO}_0(c+d,c)$ with zero residual shift and lowest weight $(0\mid l_1,\ldots,l_r,1^j,0^{s-r-j})$, where $d+1\ge l_1\ge\cdots\ge l_r\ge2$. The inducing data consist of $r$ discrete-series planes $D_{l_a}|\det|^{y_a}$, $f=c-2r$ real lines with $j$ odd signs, and the trivial representation of $\mathrm{SO}(d)$. The fixed coordinates are $\sigma/2,\sigma/2+1,\ldots,d/2-1$. If $f>0$, the specified lowest type occurs once.

**Proof plan.**

1. Match each retained positive second-row site with a first-row site or its successor. Determine its paired content $(l_a-1)/2$, enumerate unmatched sites and check the first excluded site gives a complete cut.
2. On a harmonic Schur tensor saturate the total plane degrees. The remaining first-column vector is indexed by a set $S$ of $j$ real axes. The determinant condition also permits $S^c$. If $2j<f$ its degree excludes it; at $2j=f>0$, Hodge star exchanges the two vectors and each signed middle constituent supplies one copy.

**Verification required.** Construct the signed middle-degree vectors and prove that the extremal plane weight leaves exactly the claimed exterior-column multiplicity.

**Direct dependencies.** [[node:classical_fpp.result_8_1|Lemma 8.1]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.orthogonalIntegralResidualNormalForm`. The Lean proof is outstanding.

Manuscript pp. 25–26. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/08.md#result-8-3).
