---
id: classical_fpp.result_10_1
title: Lemma 10.1 — Spherical and half-determinant residual types for quaternionic orthogonal groups
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section10
topics:
- ClassicalFPP.Section10
uses:
- classical_fpp.result_4_1
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_2_6
- classical_fpp.result_2_8
- classical_fpp.classical
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 35–36, Lemma 10.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Check each allowed direction, in particular the negative direction for $t=1/2$ and the positive direction
    for $t=-1/2$. Handle spectators, equal exponents, and the possible zero end threshold.
---

# Spherical and half-determinant residual types for quaternionic orthogonal groups

**Statement.** Let $d=2r+\delta$ with $r\ge1$, $\delta\in\{0,1\}$. Let $U_t=\det^t$, $t=0,\pm1/2$, on $\mathrm U(d)$ or the determinant double cover on which this character exists. For $\mathrm{SO}^*(2d)$ or its connected spin cover, let $J_t(x)$ be the constituent of minimal induction containing $U_t$, with compact character $U_t|_M$ and quaternionic reduced-norm exponents $x_1\ge\cdots\ge x_r\ge0$. If its infinitesimal character lies outside the fundamental parallelepiped, then for every $\epsilon=\pm1$ with $\epsilon t\le0$ the form positive on $U_t$ has a negative vector on $J_t(x)[U_t\otimes\mathfrak p^\epsilon]$.

**Proof plan.**

1. The compact centralizer is the inverse image of $\prod_i\mathrm{SU}(V_i)\times\mathrm U(\delta)$ where each $V_i$ is a two-dimensional complex plane. Check multiplicity one and least compact norm. The spectral pairs have absolute coordinates $x_i+1/2,|x_i-1/2|$, with $|t|$ added for $\delta=1$. Move the upper pairs at an ordinary gap; at a fork violation move them all.
2. Area forms on the planes give the target multiplicity space. At a quaternionic exchange the only nontrivial local type is the five-dimensional primitive exterior square; its relative scalar is $(2-u)/(2+u)$ with $u=x_i\pm x_j$. At an active end use the explicit paired-plane matrices $E,F$ and $T=[E,F]$ to obtain the scalar $(c+\epsilon t-x)/(c+\epsilon t+x)$ with $c=1/2+\delta$.
3. Use the gap to prove strict avoidance of all exchange and end zeros. If $r=1$ and $\delta=0$, the fork violation is $2x_1>1$. The moving split element has nonzero projections in both conjugate exterior squares. Their action on the character section detects the target; multiplicity preservation and Hermiticity give [[node:classical_fpp.result_2_8|Theorem 2.8]].

**Verification required.** Check each allowed direction, in particular the negative direction for $t=1/2$ and the positive direction for $t=-1/2$. Handle spectators, equal exponents, and the possible zero end threshold.

**Direct dependencies.** [[node:classical_fpp.result_4_1|Lemma 4.1]], [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.result_2_3|Lemma 2.3]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.quaternionicOrthogonal_directionalCharacter_negative`. The Lean proof is outstanding.

Manuscript pp. 35–36. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/10.md#result-10-1).
