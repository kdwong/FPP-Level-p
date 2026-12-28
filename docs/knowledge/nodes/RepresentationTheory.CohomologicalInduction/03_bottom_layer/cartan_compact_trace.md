---
id: classical_fpp.cartan_compact_trace
title: Vanishing of the compact adjoint trace
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.classical_pair_def
source:
  spans:
  - artifact: proof-classicalfpp-cartancompacttrace
    locator: line 34, ClassicalFPP.CartanPair.trace_ad_k
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CartanCompactTrace
  declarations:
  - ClassicalFPP.CartanPair.trace_ad_k
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing of the compact adjoint trace

**Statement.** Let $\mathfrak k_{\mathbb R}$ be the fixed subalgebra of the Cartan involution of an algebraic Cartan pair and let $\mathfrak k$ be its complexification. Then
$$
\operatorname{tr}_{\mathfrak k}(\operatorname{ad}x)=0
\qquad (x\in\mathfrak k).
$$

**Proof plan.**

1. The ambient Killing form restricts to a negative definite invariant bilinear form on $\mathfrak k_{\mathbb R}$. It is nondegenerate. The real adjoint operators are skew for this form, so their trace is zero by conjugation to the negative transpose.
2. Scalar extension preserves trace and carries real adjoint endomorphisms to the corresponding complex adjoint endomorphisms. Linearity gives the formula on the scalar extension, which identifies with the ambient compact subalgebra. $\square$

**Scope.** The Cartan compact trace and the projected adjoint trace formula imply that the trace of the bracket on an invariant compact complement is zero.
