---
id: classical_fpp.relative_lie_cohomology
title: The algebraic relative Chevalley–Eilenberg cochain complex
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-relativeliecohomology
    locator: line 105, ClassicalFPP.LieCochain.relativeComplex
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LieCochainDifferential
  - ClassicalFPP.LieCochainNaturality
  - ClassicalFPP.RelativeLieCohomology
  declarations:
  - ClassicalFPP.LieCochain.differential
  - ClassicalFPP.LieCochain.cartan
  - ClassicalFPP.LieCochain.action_differential
  - ClassicalFPP.LieCochain.differential_natural
  - ClassicalFPP.LieCochain.differential_square_zero
  - ClassicalFPP.LieCochain.relativeComplex
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic relative Chevalley–Eilenberg cochain complex

**Statement.** Let $\mathfrak a$ be a complex Lie algebra, $\mathfrak h\subseteq\mathfrak a$ a Lie subalgebra, and $V$ an $\mathfrak a$-module with action $\rho$. In degree $n$ let $C^n=\mathrm{Alt}^n(\mathfrak a,V)$. The differential on $C^n$ is
```math
\begin{aligned}
(df)(x_0,\ldots,x_n)
 &= \sum_{i=0}^n(-1)^i\rho(x_i)f(x_0,\ldots,\widehat{x_i},\ldots,x_n)\\
 &\quad+\sum_{0\leq i<j\leq n}(-1)^{i+j}
 f([x_i,x_j],x_0,\ldots,\widehat{x_i},\ldots,\widehat{x_j},\ldots,x_n).
\end{aligned}
```
Here a hat denotes omission. For $x\in\mathfrak a$, let $\iota_x$ denote insertion in the first argument and set it equal to zero in degree zero. Let $L_x f$ be the coefficient action by $x$ minus the sum of the actions of $[x,-]$ in the arguments. Then $\iota_xd+d\iota_x=L_x$, $L_xd=dL_x$, and $d^2=0$. The differential preserves the subspace cut out by $\iota_x f=L_x f=0$ for every $x\in\mathfrak h$, giving the relative cochain complex. It is natural under maps respecting the bracket and coefficient action.

**Proof plan.**

1. The coefficient term is the signed alternation of a linear argument and an alternating map. Twice applying signed alternation to insertion of the bracket yields twice the bracket sum, with the sign determined by the two removed positions.
2. Splitting a signed alternation at its first argument gives the contraction identities. The antisymmetry of the bracket and that of successive insertions give Cartan's formula. The coefficient action and Jacobi identity give $L_xd=dL_x$.
3. Inserting $x$ in $d^2 f$ and applying the preceding identities gives $\iota_xd^2 f=d^2\iota_xf$. Induction on degree gives zero after every insertion, hence $d^2 f=0$. The same identities show preservation of both defining relative conditions. Naturality follows by applying the maps to each summand of the differential. $\square$

**Scope.** The relative complex uses a Lie subalgebra and its infinitesimal action. Its identification with the complex that computes the derived functors for algebraic pairs requires the algebraic compact action and the comparison with a resolution. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
