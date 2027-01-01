---
id: classical_fpp.signature_form_transfer
title: Both inertia indices under preservation of forms
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-homologysignatureindex
    locator: ClassicalFPP.signature_indices_le_of_formPreserving
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HomologySignatureIndex
  declarations:
  - ClassicalFPP.signature_indices_le_of_formPreserving
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Both inertia indices under preservation of forms

**Statement.** Let $F$ be an ordered field, let $V$ and $W$ be finite-dimensional $F$-vector spaces, and let $Q$ and $H$ be quadratic forms on $V$ and $W$, respectively. Write $i_+(Q)$ and $i_-(Q)$ for the maximal dimensions of positive and negative definite subspaces. If an $F$-linear map $f:V\to W$ satisfies $H(fv)=Q(v)$ for every $v\in V$, then
```math
i_+(Q)\leq i_+(H),\qquad i_-(Q)\leq i_-(H).
```

**Proof.** The restriction of $f$ to a positive definite subspace of $V$ is injective: a nonzero vector in its kernel would satisfy $0=H(0)=Q(v)>0$. Its image is positive definite for $H$ and has the same dimension. Apply this to a subspace of dimension $i_+(Q)$. Applying the same argument to $-Q$ and $-H$ proves the negative inequality. $\square$

**Scope.** This is the finite-dimensional implication required after proving the actual bottom-layer form identity in [Theorem 2.3](../../../paper/02.md#L35). It does not establish that identity, survival in the selected irreducible subquotient, or the lowest-type correspondence.
