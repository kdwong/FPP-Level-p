---
id: classical_fpp.result_10_2
title: Theorem 10.2 — First-level indefiniteness for quaternionic orthogonal groups
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section10
topics:
- ClassicalFPP.Section10
uses:
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_5
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_10_1
- classical_fpp.bottom
- classical_fpp.branching
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 36–38, Theorem 10.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: An isolated, unpaired integral zero requires its own boundary argument. Prove the residual shift of infinitesimal
    character vanishes before comparing the two least absolute coordinates; include both dominant signs at the type
    D fork.
---

# First-level indefiniteness for quaternionic orthogonal groups

**Statement.** Let $X$ be an irreducible Hermitian Harish--Chandra module for $\mathrm{SO}^*(2n)$ or its connected spin double cover, with real infinitesimal character outside the fundamental parallelepiped. If $X$ admits no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic, its invariant form is indefinite through the first noncompact level.

**Proof plan.**

1. For $b_i=\mu_i+n+1-2i$, fold by absolute value. Subtract $(n-1,\ldots,0)$ and average ties to obtain $c(B)=B-n_{<}(B)-(\mathrm{mult}(B)-1)/2$. On the integral lattice take the longest string of pairs $\pm(2j-1+\delta)$, where $\delta$ indicates a zero site; include the zero with a nonempty string. On the half-integral lattice take the maximal alternating string starting at absolute site $1/2$ and containing $3/2$. These complete blocks, when present, give the character datum of [[node:classical_fpp.result_10_1|Lemma 10.1]].
2. Prove an allowed exterior-square direction survives each exterior inequality. For $t=0$ simultaneous failure would extend the maximal string. For $t=\pm1/2$ failure of the required direction would extend the alternating string. The exterior-square Pieri rule supplies ambient tensor occurrence.
3. Under first-level positivity, any upper spectral pair in the retained interval forces an ordinary gap or a fork violation in that interval, contrary to [[node:classical_fpp.result_10_1|Lemma 10.1]]. At an isolated zero only one adjacent site of absolute value two can touch the junction; choose its folded row to be raised. Apply the unitary separation lemmas and verify that the resulting parabolic is proper. Its good-range realization of the selected module gives the excluded weakly good realization. For a terminal violation use zero reduction, or the two least retained absolute coordinates when the interval is nonempty; with no interval and no zero apply [[node:classical_fpp.result_3_7|Lemma 3.7]].

**Verification required.** An isolated, unpaired integral zero requires its own boundary argument. Prove the residual shift of infinitesimal character vanishes before comparing the two least absolute coordinates; include both dominant signs at the type D fork.

**Direct dependencies.** [[node:classical_fpp.result_3_2|Lemma 3.2]], [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.result_10_1|Lemma 10.1]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.quaternionicOrthogonal_outsideFPP_indefinite`. The Lean proof is outstanding.

Manuscript pp. 36–38. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/10.md#result-10-2).
