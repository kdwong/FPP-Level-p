---
id: classical_fpp.compact_restriction_semisimple
title: Complete reducibility under compact restriction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_positive_forms
source:
  spans:
  - artifact: proof-classicalfpp-compactsemisimple
    locator: line 52, ClassicalFPP.RationalComodule.restriction_semisimple_of_compactPoints
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactSemisimple
  declarations:
  - ClassicalFPP.representation_semisimple_of_positive_invariant
  - ClassicalFPP.RationalComodule.finite_restriction_semisimple_of_compactPoints
  - ClassicalFPP.RationalComodule.restriction_semisimple_of_compactPoints
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Complete reducibility under compact restriction

**Theorem.** Let $K$ be a compact Hausdorff topological group, let $B$ be a commutative complex Hopf algebra, and let $\varepsilon:K\to\operatorname{Hom}_{\mathbb C\text{-alg}}(B,\mathbb C)$ be a group homomorphism for the convolution multiplication determined by the Hopf structure. Suppose that $k\mapsto\varepsilon(k)(b)$ is continuous for every $b\in B$. For every right $B$-comodule $(V,\delta)$, the representation

$$\rho(k)v=(\operatorname{id}_V\otimes\varepsilon(k))\delta(v)$$

is completely reducible: $V$ is an algebraic direct sum of irreducible $K$-invariant subspaces. This includes representations of infinite dimension and requires no separation hypothesis on $\varepsilon$.

**Proof.** In finite dimension, compact averaging supplies a positive definite invariant Hermitian form. The orthogonal complement of every invariant subspace is invariant and is a direct complement. Hence every finite-dimensional restriction is semisimple.

Every vector belongs to a finite-dimensional rational subcomodule. Its restriction is a semisimple $\mathbb C[K]$-submodule by the preceding argument. These submodules span $V$, and a sum of semisimple submodules is semisimple. $\square$

**Scope.** The conclusion concerns representations of $K$. Identifying irreducible rational $B$-comodules with irreducible $K$-types still requires separation of the coordinate algebra.
