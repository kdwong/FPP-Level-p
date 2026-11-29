---
id: classical_fpp.result_5_2
title: Theorem 5.2 — Complex classical groups regarded as real
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section05
topics:
- ClassicalFPP.Section05
uses:
- classical_fpp.result_5_1
- classical_fpp.complexinput
- classical_fpp.roots
- classical_fpp.bottom
- classical_fpp.branching
- classical_fpp.classical
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 13, Theorem 5.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Dong–Wong's fully supported result applies to the selected violating factor. Lemma 5.1 supplies the weakly
    good realization used in the reduction; ambient tensor occurrence is required for the transfer of the negative
    type.
---

# Complex classical groups regarded as real

**Statement.** Let $G$ be a complex classical simple group regarded as real. For an irreducible Hermitian module $X$ with real infinitesimal character, assume that no proper $\theta$-stable parabolic realizes $X$ by weakly good cohomological induction. If the dominant infinitesimal character is outside the fundamental parallelepiped, the invariant form has both signs on the lowest and first-level compact isotypic spaces. Here $\mathfrak p$ is the complex adjoint representation of the compact form.

**Proof plan.**

1. Write $X=J(\lambda,-w\lambda)$ with lowest weight $\eta$, and use the Levi $M$ containing the Levi perpendicular to $\eta$ in the Dong–Wong reduction. Write $\Lambda=s\lambda$ dominant, $x=sws^{-1}$, and choose a simple coroot with pairing greater than one. If all simple Levi factors satisfy their bounds, each transported Levi simple coroot has zero coefficient on that coroot; hence $sW(M)s^{-1}\subset W_I$. [[node:classical_fpp.result_5_1|Lemma 5.1]] gives an actual isomorphism in the strict good range, hence a proper weakly good realization contrary to the hypothesis.
2. For a violating factor write $J(\Lambda_H,-y\Lambda_H)$ with lowest weight $\tau$. If $\tau=0$, then $y\Lambda_H=-\Lambda_H$ and no fundamental coweight is fixed. For spin type B or fundamental type C, the first coordinate of $y\Lambda_H$ is negative by $\Lambda_H+y\Lambda_H\in W(H)\tau$ and $(\Lambda_H)_1>\|\tau\|_\infty$. Deletion of any node prevents a sign change on the initial coordinate block, proving full support in the required normalized parametrization.
3. Use the negative compact types of Dong–Wong, §4. The changes are the highest root for a spherical factor, $e_1$ for a spin factor in B, and $e_1-e_i$ ($i\ge2$) or $e_1+e_{i+1}$ (when a zero coordinate remains) for $\tau=(1^i,0^j)$ in C. Keep the other factors at their lowest types and transfer to the dominant weight $\eta+\beta$.
4. Apply the root-vector tensor criterion: $(\operatorname{ad}E_\alpha)^{1+\langle\eta,\alpha^\vee\rangle}v_\beta=0$ for every simple root. Check the short internal strings in B and C; outside the Levi $\beta-\alpha$ is not a root and dominance of $\eta+\beta$ bounds the upward string. Thus the transferred type occurs in $V_\eta\otimes\mathfrak p$. Its central character agrees with that of $V_\eta$.

**Verification required.** Dong–Wong's fully supported result applies to the selected violating factor. [[node:classical_fpp.result_5_1|Lemma 5.1]] supplies the weakly good realization used in the reduction; ambient tensor occurrence is required for the transfer of the negative type.

**Direct dependencies.** [[node:classical_fpp.result_5_1|Lemma 5.1]], [[node:classical_fpp.complexinput|The complex-group reduction and its detecting compact types]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]].

Proposed declaration · `ClassicalFPP.complex_classical_first_level`. The Lean proof is outstanding.

Manuscript pp. 13. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/05.md#result-5-2).
