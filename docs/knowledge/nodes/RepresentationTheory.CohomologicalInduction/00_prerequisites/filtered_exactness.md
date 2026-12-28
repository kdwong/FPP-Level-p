---
id: classical_fpp.filtered_exactness
title: Exactness from exhaustive filtration quotients
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-filteredexactness
    locator: line 31, ClassicalFPP.exact_of_successiveFiltration
lean:
  repository: fpp
  modules:
  - ClassicalFPP.FilteredExactness
  declarations:
  - ClassicalFPP.successiveFiltrationMap
  - ClassicalFPP.exact_of_successiveFiltration
  - ClassicalFPP.exact_of_finite_descendingFiltration
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exactness from exhaustive filtration quotients

**Statement.** Let $A\xrightarrow{f}B\xrightarrow{g}C$ be a complex of vector spaces with increasing filtrations indexed by $\mathbb N$. Assume that the filtration of $B$ is exhaustive and both maps preserve the filtrations. If the complex on the terms of filtration degree zero and the complexes on every successive filtration quotient are exact at their middle terms, then $\ker g=\operatorname{im}f$.

**Proof plan.**

1. Let $x\in\ker g$ have filtration degree at most $i+1$. The class of $x$ in the successive quotient belongs to the kernel there. Exactness on the quotient gives a representative $y$ in the same filtration degree of $A$, such that $x-fy$ has filtration degree at most $i$.
2. Since $gf=0$, the difference $x-fy$ is a cycle. Induction on the filtration bound, starting with degree zero, gives a preimage of $x$. Exhaustivity gives a finite bound for every cycle. $\square$

**Scope.** The criterion applies to the shifted Poincaré–Birkhoff–Witt filtration once exactness of its associated graded complex has been established.

There is also a finite descending form. Suppose $G^0B=B$ and $G^NB=0$. If, for every $i<N$ and every $x\in G^iB\cap\ker g$, there exists $y\in A$ with $x-fy\in G^{i+1}B$, then the complex is exact at $B$. Repeated correction preserves the cocycle condition because $gf=0$ and reaches zero after at most $N$ steps.
