---
id: classical_fpp.result_7_1
title: Lemma 7.1 — Quaternionic contents and transfer above the nonnegativity wall
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.classical
- classical_fpp.bottom
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 19, Lemma 7.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Use strict content greater than one. Both the value one and a double site of content one-half must be retained
    in the subsequent residual argument.
---

# Quaternionic contents and transfer above the nonnegativity wall

**Statement.** For $G=\mathrm{Sp}(p,q)$ let the dominant compact weight be $(\alpha\mid\beta)$ and the two rows of sites be $\alpha_i+2(p+1-i)$ and $\beta_j+2(q+1-j)$. The content of a site $B$ is $c(B)=B-1-n_{<}(B)-(\operatorname{mult}(B)-1)/2\ge1/2$. Positive blocks give unitary data up to a determinant twist. On blocks of content strictly greater than one, a directional witness satisfying the unitary row inequalities transfers to the ambient first level with its relative signature.

**Proof plan.**

1. Order the sites, subtract $(p+q,\ldots,1)$ and average the ties. Each row has spacing at least two, and the smallest site is at least two. The unitary translations $(p+1,q+1)$ together with the additional noncompact shifts $(q,p)$ give equal total shifts in the two rows.
2. A terminal compact entry equal to zero has site two, of content $1$ or $1/2$. Thus lowering such an entry is excluded by the support assumption. This argument also applies after a permitted reversal of a parallelogram.
3. The defining representations $E,F$ of the compact factors are minuscule. Verify the dominant changes $\alpha\pm e_i$ and $\beta\pm e_j$ in the appropriate tensor products, and apply bottom-layer transfer to $E\boxtimes F$.

**Verification required.** Use strict content greater than one. Both the value one and a double site of content one-half must be retained in the subsequent residual argument.

**Direct dependencies.** [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.quaternionicSymplectic_positiveContent_transfer`. The Lean proof is outstanding.

Manuscript pp. 19. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/07.md#result-7-1).
