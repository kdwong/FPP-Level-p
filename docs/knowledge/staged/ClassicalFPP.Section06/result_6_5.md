---
id: classical_fpp.result_6_5
title: Lemma 6.5 — Enlargement by the terminal compact plateau
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_6_1
- classical_fpp.classical
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 17, Lemma 6.5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Check the boundary alternatives $X_q=n_0+2p+1$ and an exterior site at $n_0+2p+2$, including tied absolute
    sites. Completeness is necessary for the intermediate Levi.
---

# Enlargement by the terminal compact plateau

**Statement.** Use the positive boundary of §6.3. If $\mu_P=b_0+1$ with $P>0$, include its maximal constant run of length $p$ and the $q$ negative exterior absolute sites $X_i\le n_0+2p+1$ in increasing order. Otherwise set $p=q=0$. Write $X_i=n_0+2r_i+\epsilon_i$, $\epsilon_i\in\{0,1\}$, and $m=p-q$. This segment consists of complete blocks. The paired contents are $\gamma_i=r_i-i+(1+\epsilon_i)/2$; the unmatched positive contents are $1,\ldots,m$.

**Proof plan.**

1. Let $B_r=n_0+2r$. Spacing gives $1\le r_1<\cdots<r_q\le p$. Count the sites below $B_{r_i}$, obtaining $n_0+r_i+i-2$, and apply (6.1) at both sites in the pair.
2. At an unmatched site $B_r$, its content is $r-\#\{i:r_i<r\}$. Count through the last included site to obtain strict separation from the next exterior content. At $p=0$ use the original cut at content $1/2$.

**Verification required.** Check the boundary alternatives $X_q=n_0+2p+1$ and an exterior site at $n_0+2p+2$, including tied absolute sites. Completeness is necessary for the intermediate Levi.

**Direct dependencies.** [[node:classical_fpp.result_6_1|Lemma 6.1]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]].

Proposed declaration · `ClassicalFPP.splitSymplectic_enlargedSegment_contents`. The Lean proof is outstanding.

Manuscript pp. 17. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-5).
