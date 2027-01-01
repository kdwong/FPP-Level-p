---
id: classical_fpp.polynomial_koszul_homotopy
title: Polynomial and exterior degree in the Koszul homotopy
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.exterior_action_product
- classical_fpp.lie_chain_boundary
source:
  spans:
  - artifact: proof-classicalfpp-polynomialkoszulgrading
    locator: line 118, ClassicalFPP.LieCochain.polynomialKoszul_cycle_preimage
lean:
  repository: fpp
  modules:
  - ClassicalFPP.KoszulExteriorOperators
  - ClassicalFPP.PolynomialKoszulHomotopy
  - ClassicalFPP.PolynomialKoszulGrading
  declarations:
  - ClassicalFPP.LieCochain.exteriorContraction_insertion
  - ClassicalFPP.LieCochain.sum_exteriorInsertion_contraction
  - ClassicalFPP.LieCochain.polynomialKoszul_homotopy_tmul
  - ClassicalFPP.LieCochain.polynomialKoszulBoundary_degree
  - ClassicalFPP.LieCochain.polynomialKoszulHomotopy_degree
  - ClassicalFPP.LieCochain.polynomialKoszul_cycle_preimage
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial and exterior degree in the Koszul homotopy

**Statement.** Let $(w_i)_{i\in I}$ be a finite basis of a complex vector space $W$ and let $(w_i^*)_{i\in I}$ be its dual basis. On $\bigwedge W\otimes_{\mathbb C}\mathbb C[X_i\mid i\in I]$, write $\iota_{w_i^*}$ for contraction by $w_i^*$. Define
```math
d=\sum_{i\in I}\iota_{w_i^*}\otimes X_i,\qquad
s=\sum_{i\in I}(w_i\wedge-)\otimes\frac{\partial}{\partial X_i}.
```

If $v\in\bigwedge^nW$ with $n>0$ and $p$ is homogeneous of polynomial degree $k$, then
```math
(ds+sd)(v\otimes p)=(n+k)(v\otimes p).
```

**Proof plan.**

1. Contraction and exterior multiplication satisfy
$\iota_{w_i^*}(w_j\wedge-)+(w_j\wedge-)\iota_{w_i^*}=\delta_{ij}$.
The polynomial product rule gives
$\partial(X_i p)/\partial X_j=\delta_{ij}p+X_i\,\partial p/\partial X_j$.

2. The sum of the resulting exterior operators $(w_i\wedge-)\iota_{w_i^*}$ acts in degree $n$ by $n$, and Euler's homogeneous polynomial identity gives $\sum_i X_i\,\partial p/\partial X_i=kp$. Adding the two contributions gives the formula. $\square$

**Scope.** Both operators preserve total degree, defined as the sum of polynomial and exterior degrees. In positive exterior degree, a homogeneous cycle $z$ of total degree $r>0$ is the boundary of $r^{-1}s(z)$ in the same total degree.
