---
id: classical_fpp.result_a_2
title: Theorem A.2 — Nonunitarity in even-dimensional real hyperbolic rank one
kind: theorem
status: staged
primary_topic: ClassicalFPP.AppendixA
topics:
- ClassicalFPP.AppendixA
uses:
- classical_fpp.dirac
- classical_fpp.endpoint
- classical_fpp.standard
- classical_fpp.branching
- classical_fpp.forms
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 39–40, Theorem A.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Use the diagonal spin cover for the Dirac module, prove that the chosen lowest types survive in the Langlands
    quotient, and invoke endpoint unitarity only for the integral series.
---

# Nonunitarity in even-dimensional real hyperbolic rank one

**Statement.** For $n\ge1$, every nonunitarizable irreducible Hermitian module with real infinitesimal character for $\operatorname{Spin}_0(2n,1)$ or $\mathrm{SO}_0(2n,1)$ has opposite signs on a lowest compact type $V_\mu$ and on an occurring constituent of $V_\mu\otimes\mathfrak p$.

**Proof plan.**

1. Normalize the form on $V_\mu$, equip the full Clifford spinor $S$ with its positive compact form, and apply the symmetric Dirac operator $D$ to $v\in V_\gamma\subset V_\mu\otimes S$. Then $(Dv,Dv)=(\|\gamma+\rho_K\|^2-\|\Lambda\|^2)(v,v)$ and $Dv\in(\mathfrak p V_\mu)\otimes S$.
2. A nonunitary module is nontempered and has real exponent $\nu>0$. For $n\ge2$ let $b=(b_1,\ldots,b_{n-1})$ be its dominant compact inducing weight. If $b$ is integral with $j$ positive entries, set $t=n-j-1/2$. Rank-one complementary-series unitarity and endpoint unitarity imply $\nu>t$. Use $\mu=(b,0)$ and $\gamma=(b_1-1/2,\ldots,b_j-1/2,(1/2)^{n-j})$, which gives $t^2-\nu^2<0$.
3. For half-integral $b$ take $\mu=(b,1/2)$ and $\gamma=(b_1-1/2,\ldots,b_{n-1}-1/2,0)$, giving $-\nu^2<0$. Prove occurrence by orthogonal branching and minuscule tensoring. In rank $n=1$ the circle weights give $1/4-\nu^2$ in the integral series and $-\nu^2$ in the genuine series. A negative vector in $(\mathfrak pV_\mu)\otimes S$ gives one in an occurring compact isotypic component of $\mathfrak pV_\mu$.

**Verification required.** Use the diagonal spin cover for the Dirac module, prove that the chosen lowest types survive in the Langlands quotient, and invoke endpoint unitarity only for the integral series.

**Direct dependencies.** [[node:classical_fpp.dirac|Parthasarathy's Dirac square]], [[node:classical_fpp.endpoint|Rank-one unitarity at the endpoint]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.evenHyperbolicNonunitaryFirstLevel`. The Lean proof is outstanding.

Manuscript pp. 39–40. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/A.md#result-a-2).
