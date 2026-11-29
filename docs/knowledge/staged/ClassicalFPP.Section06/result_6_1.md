---
id: classical_fpp.result_6_1
title: Lemma 6.1 — Transfer at the split symplectic junction
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.bottom
- classical_fpp.branching
- classical_fpp.classical
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 14, Lemma 6.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Handle empty rows, a zero site, and each permitted reversal of a parallelogram. Prove dominance and the
    horizontal strip separately; a tensor-product weight alone does not give a sign in the selected module.
---

# Transfer at the split symplectic junction

**Statement.** Let $G=\mathrm{Sp}(2n,\mathbb R)$, $K=\mathrm U(n)$, and let $\mu$ be a lowest compact weight. Fold its shifted sites $y_i=\mu_i+n+1-2i$ at zero. A directional unitary first-level type supported on consecutive positive-content blocks, satisfying the outer unitary bottom-layer inequalities, gives an ambient first-level type with the same relative signature.

**Proof plan.**

1. Set $B=|y_i|$ and $d(B)=B-1-n_{<}(B)-\mathbf1_{\mathrm{mult}(B)=2}/2$, where $n_{<}$ counts sites of smaller absolute value with multiplicity. Subtract $(n,\ldots,1)$ from the ordered absolute sites, average each tied pair, and truncate below zero. The content at $i$ is $\operatorname{sgn}(y_i)\max(0,d(B))$.
2. For $d$ positive sites and $e=n-d$ remaining sites, translate the two compact rows by $e$ and $d$, reversing and negating the second row. The noncompact shifts on the two rows are $d+1$ and $e+1$; hence the difference between the inducing data is a common determinant twist.
3. Unfold the change to $\pm(e_i+e_j)$ with $i\le d<j$. If the compact difference at the junction is zero, both adjacent contents vanish; if it is one, at least one vanishes. Check dominance across the cut and the horizontal two-box strip condition for $\operatorname{Sym}^2\mathbb C^n$ or its dual. Apply bottom-layer signature transfer.

**Verification required.** Handle empty rows, a zero site, and each permitted reversal of a parallelogram. Prove dominance and the horizontal strip separately; a tensor-product weight alone does not give a sign in the selected module.

**Direct dependencies.** [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]].

Proposed declaration · `ClassicalFPP.splitSymplectic_positiveBlock_signature_transfer`. The Lean proof is outstanding.

Manuscript pp. 14. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-1).
