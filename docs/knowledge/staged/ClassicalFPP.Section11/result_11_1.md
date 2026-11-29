---
id: classical_fpp.result_11_1
title: Lemma 11.1 — Inflation preserves first level and weakly good realizations
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section11
topics:
- ClassicalFPP.Section11
uses:
- classical_fpp.covering
- classical_fpp.level
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 38, Lemma 11.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Prove both directions, including equality in the shifted root pairings. Descent and inflation preserve
    the isomorphism to the specified nonzero induced module.
---

# Inflation preserves first level and weakly good realizations

**Statement.** Let $\pi:G_1\to G_2$ be a finite central covering of connected semisimple groups. For an irreducible $(\mathfrak g,K_2)$-module $X$, inflation identifies the full spaces $X_{\leq\mathfrak p}$ and their Hermitian forms. The inflated module admits a proper weakly good realization if and only if $X$ does, including when some shifted nilradical coroot pairings vanish.

**Proof plan.**

1. Write $D=\ker\pi$. Every compact type in the inflation is trivial on $D$; so is $\mathfrak p$. Identify their full multiplicities, tensor tests and compact norms. For each realization upstairs the central character on the inducing datum is the one on the nonzero induced module, because $D$ acts trivially on the nilradical. Thus the datum descends. Conversely inflate the functor and the datum. The parabolic and all shifted root pairings agree under the Lie algebra identification.

**Verification required.** Prove both directions, including equality in the shifted root pairings. Descent and inflation preserve the isomorphism to the specified nonzero induced module.

**Direct dependencies.** [[node:classical_fpp.covering|Descent of modules under a finite central covering]], [[node:classical_fpp.level|All lowest types and their first noncompact level]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.finiteCentralCover_firstLevel_weaklyGoodRange`. The Lean proof is outstanding.

Manuscript pp. 38. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/11.md#result-11-1).
