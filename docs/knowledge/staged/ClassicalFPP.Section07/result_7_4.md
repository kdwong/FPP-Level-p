---
id: classical_fpp.result_7_4
title: Theorem 7.4 — First-level indefiniteness for the quaternionic symplectic group
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_3_3
- classical_fpp.result_3_5
- classical_fpp.result_3_6
- classical_fpp.result_7_1
- classical_fpp.result_7_2
- classical_fpp.result_7_3
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 23, Theorem 7.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Do not apply the unitary transfer theorem to a terminal zero of content one. In the case $\ell\ge1$, a
    neighboring block used for an in-gap witness must itself have content greater than one.
---

# First-level indefiniteness for the quaternionic symplectic group

**Statement.** Let $X$ be an irreducible Hermitian Harish--Chandra module of $\mathrm{Sp}(p,q)$ with real infinitesimal character outside the fundamental parallelepiped. Assume that $X$ admits no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Its invariant form takes both signs through the first noncompact level.

**Proof plan.**

1. Choose an absolute gap $(\ell,h)$ of length greater than one after adjoining zero. If all blocks of content $1/2$ or $1$ had upper endpoint at most $\ell$, [[node:classical_fpp.result_7_1|Lemma 7.1]] and the unitary separation argument would give a proper good-range realization of the selected module, hence a weakly good realization contrary to the hypothesis. Hence one of the exceptional pairs reaches $h$.
2. The fixed compact string from zero to $m$ cannot cross the gap, so $m\le\ell$. In the residual factor move exactly the lines with $k\le1$ and $x+(k+1)/2\ge h$. Show every fixed line satisfies the bound of [[node:classical_fpp.result_7_3|Proposition 7.3]], treating $\ell<1$ separately.
3. For a moving weight-zero pair both absolute endpoints lie on the upper side, giving $x>\ell+3/2$. At weight one prove $x>\ell$ and exclude $x\le1/2$ since $1-x$ would lie in the open gap. Apply [[node:classical_fpp.result_7_3|Proposition 7.3]].

**Verification required.** Do not apply the unitary transfer theorem to a terminal zero of content one. In the case $\ell\ge1$, a neighboring block used for an in-gap witness must itself have content greater than one.

**Direct dependencies.** [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_7_1|Lemma 7.1]], [[node:classical_fpp.result_7_2|Proposition 7.2]], [[node:classical_fpp.result_7_3|Proposition 7.3]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.quaternionicSymplectic_outsideFPP_indefinite`. The Lean proof is outstanding.

Manuscript pp. 23. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/07.md#result-7-4).
