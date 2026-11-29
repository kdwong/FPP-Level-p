---
id: classical_fpp.result_2_3
title: Lemma 2.3 — The relative scalar of a transition
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.result_2_2
- classical_fpp.rankone
- classical_fpp.standard
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 4, Lemma 2.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: A possible constant sign is immaterial for injectivity. To conclude a sign for a Hermitian form, the Weyl
    identification and the normalization on $U$ must be fixed explicitly.
---

# The relative scalar of a transition

**Statement.** Assume that $U$ and $\tau$ occur once in the compact induction. On the chosen transition to $\tau$ assume that the projected derived-Levi term vanishes, the compact and half-density terms sum to $\kappa\Phi$, and the split-parameter term is $u\Phi$, where $\Phi\ne0$. For opposite parabolics the relative scalar on $\tau$ of the standard intertwiner normalized on $U$ is $(u-\kappa)/(u+\kappa)$, up to a constant sign for a fixed Weyl identification.

**Proof plan.**

1. Opposition reverses the compact correction and half-density term and retains the chosen parameter term. Use multiplicity one to express the intertwining identity as $a_\tau(u)(u+\kappa)\Phi=(u-\kappa)\Phi$.
2. Cancel $\Phi$ on the regular set. Express the continuation as a rational identity, then specialize only where the appropriate normalized operator is regular.

**Verification required.** A possible constant sign is immaterial for injectivity. To conclude a sign for a Hermitian form, the Weyl identification and the normalization on $U$ must be fixed explicitly.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.rankone|Rank-one normalized transitions]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]].

Proposed declaration · `ClassicalFPP.opposite_intertwiner_transition_scalar`. The Lean proof is outstanding.

Manuscript pp. 4. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-3).
