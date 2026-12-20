---
id: classical_fpp.matrix
title: Constant rank and Hermitian inertia
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 7–8, Theorem 3.12, constant rank and inertia on the selected compact type
lean:
  repository: fpp
  modules:
  - ClassicalFPP.Inertia
  - ClassicalFPP.HermitianInertia
  - ClassicalFPP.RestrictedRank
  declarations:
  - ClassicalFPP.inertia_locallyConstant
  - ClassicalFPP.inertia_eq_of_preconnected
  - ClassicalFPP.matrixRealQuadratic_radical
  - ClassicalFPP.hermitian_inertia_locallyConstant
  - ClassicalFPP.hermitian_inertia_eq_of_preconnected
  - ClassicalFPP.finrank_range_comp_of_injOn
  - ClassicalFPP.rank_mul_of_injOn
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Constant rank and Hermitian inertia

**Statement.** Let $A:T\to\operatorname{Herm}_n(\mathbb C)$ be continuous and of constant rank, with $T$ a topological space. For $q_t(v)=\operatorname{Re}(\overline v^{\,t} A(t)v)$ on $\mathbb C^n$ regarded as real, let $n_\pm(q_t)$ be the maximal real dimensions of positive and negative definite subspaces. These indices are locally constant. In particular,
$$
T\text{ connected}\quad\Longrightarrow\quad n_\pm(q_t)=n_\pm(q_s)\quad(s,t\in T).
$$
The same holds for continuous families of real quadratic forms with constant radical dimension. For linear maps $U\xrightarrow{B}V\xrightarrow{C}W$, with $U$ finite-dimensional, $\ker C\cap\operatorname{im}B=0$ implies $\operatorname{rank}(CB)=\operatorname{rank}B$.

**Proof plan.**

1. Choose maximal definite subspaces at a fixed parameter. Compactness of their unit spheres implies persistence of definiteness nearby. Mathlib's Sylvester law gives $p(t)+m(t)+\dim\operatorname{rad}(q_t)=\dim_{\mathbb R}V$; hence neither index can increase. The fibres of the pair of indices are open and closed.
2. The radical of $q_t$ is $\ker A(t)$ with scalars restricted to $\mathbb R$, and its dimension is $2(n-\operatorname{rank}A(t))$. For the composition identity, restricted injectivity gives $\ker(CB)=\ker B$; apply rank–nullity. $\square$

**Scope.** The recorded indices are those of the underlying real quadratic form, including singular matrices. They are twice the usual complex Hermitian indices; no invertibility assumption is imposed on a complementary factor outside $\operatorname{im}B$.

Verified declarations are listed above.
