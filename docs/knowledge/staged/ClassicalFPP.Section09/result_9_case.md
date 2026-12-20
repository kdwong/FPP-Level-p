---
id: classical_fpp.result_9_case
title: Conclusion 9.case — $G=\mathrm{SL}(N,\mathbb R)$ or $\mathrm{SU}^*(2n)$
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_9_2
- classical_fpp.gltransfer
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 32, conclusion of Section 9
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: In even real dimension the detecting vector must belong to the prescribed orientation after restriction
    to the positive-determinant subgroup.
---

# $G=\mathrm{SL}(N,\mathbb R)$ or $\mathrm{SU}^*(2n)$

**Statement.** For $G=\mathrm{SL}(N,\mathbb R)$ or $\mathrm{SU}^*(2n)$, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof plan.**

1. For a spherical inducing factor let $W_{\mathbb F}(s)$ be the complexified traceless self-adjoint matrices. [[node:classical_fpp.result_9_1|Lemma 9.1]], with the form positive on the spherical line, gives $$\nu_i-\nu_{i+1}>\dim_{\mathbb R}\mathbb F\quad\Longrightarrow\quad n_-(J(\nu)[W_{\mathbb F}(s)])>0.$$ Transfer by [[node:classical_fpp.result_9_2|Proposition 9.2]] and extend by positive scalars for $\mathrm{SU}^*(2n)$ and odd $N$. For $N=2$ use $\mathrm{SL}(2,\mathbb R)\simeq\mathrm{SU}(1,1)$.
2. For even $N\geq4$, extend to the positive-determinant group and then extend or induce across its two components. Prove that a proper weakly good realization would restrict to one of the original module.
3. In the induced case distinguish the two orientations, prove the witness occurs in the prescribed summand, and use the signed orthogonal Pieri rule for the complex-factor witness.

**Verification required.** In even real dimension the detecting vector must belong to the prescribed orientation after restriction to the positive-determinant subgroup.

**Direct dependencies.** [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_9_2|Proposition 9.2]], [[node:classical_fpp.gltransfer|General linear transfer and tempered irreducibility]].

[Paper, p. 32](../../../../paper/FPP_Classical_Revised.pdf#page=32) · [TeX source, line 1737](../../../../paper/FPP_Classical_Revised.tex#L1737).
