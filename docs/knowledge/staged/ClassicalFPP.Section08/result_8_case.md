---
id: classical_fpp.result_8_case
title: Conclusion 8.case — $G=\mathrm{SO}^*(2n)$ and its connected spin cover
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_3_5
- classical_fpp.result_8_1
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 30, conclusion of Section 8
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Check the compact character descends to the chosen form and the boundary inequalities put the witness
    in the ambient tensor product.
---

# $G=\mathrm{SO}^*(2n)$ and its connected spin cover

**Statement.** For $G=\mathrm{SO}^*(2n)$ and its connected spin cover, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof plan.**

1. Fold the signed compact sites and take the maximal paired or alternating residual interval. In [[node:classical_fpp.result_8_1|Lemma 8.1]] its lowest type is $U_t=\det^t$, $t=0,\pm\tfrac12$. On $\mathrm{SO}^*(2d)$ set $\mathfrak p^+=\bigwedge^2\mathbb C^d$ and $\mathfrak p^-=(\mathfrak p^+)^*$. With the form positive on $U_t$, $$\Lambda(J_t(x))\notin\mathrm{FPP},\quad \epsilon t\le0\quad\Longrightarrow\quad n_-\bigl(J_t(x)[U_t\otimes\mathfrak p^\epsilon]\bigr)>0.$$
2. Check that at least one direction with $\epsilon t\leq0$ is bottom layer and occurs by exterior Pieri. Handle the isolated integral zero separately.
3. Use the residual bound and spectral separation for an ordinary gap; for a terminal violation apply the residual fork bound or full unitary Levi separation.

**Verification required.** Check the compact character descends to the chosen form and the boundary inequalities put the witness in the ambient tensor product.

**Direct dependencies.** [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.result_3_3|Lemma 3.3]], [[node:classical_fpp.result_3_4|Lemma 3.4]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_8_1|Lemma 8.1]].

[Paper, p. 30](../../../../paper/FPP_Classical_Revised.pdf#page=30) · [TeX source, line 1630](../../../../paper/FPP_Classical_Revised.tex#L1630).
