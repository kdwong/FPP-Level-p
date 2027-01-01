---
id: classical_fpp.compact_hecke_integral
title: The normalized algebraic integral and projection to invariants
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_algebra
- classical_fpp.compact_hecke_comodule
source:
  spans:
  - artifact: proof-classicalfpp-compactheckeintegral
    locator: line 113, ClassicalFPP.CompactHecke.exists_invariant_preimage
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHeckeIntegral
  declarations:
  - ClassicalFPP.CompactHecke.integralAtTrivial_one
  - ClassicalFPP.CompactHecke.integralAtTrivial_left
  - ClassicalFPP.CompactHecke.integralAtTrivial_right
  - ClassicalFPP.CompactHecke.leftIntegral_eq
  - ClassicalFPP.CompactHecke.coact_averageAtTrivial
  - ClassicalFPP.CompactHecke.averageAtTrivial_of_invariant
  - ClassicalFPP.CompactHecke.map_averageAtTrivial
  - ClassicalFPP.CompactHecke.exists_invariant_preimage
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The normalized algebraic integral and projection to invariants

**Statement.** Let $C$ be a commutative Hopf algebra over $\mathbb C$ that is the internal direct sum of subcoalgebras $C_i$, one of which is $\mathbb C1$. Let $\lambda\in C^*$ be the counit on $\mathbb C1$ and zero on every other summand. For the convolution product on $C^*$,
```math
f\lambda=\lambda f=f(1)\lambda\quad(f\in C^*),\qquad\lambda(1)=1.
```
Every $\mu\in C^*$ satisfying $f\mu=f(1)\mu$ for all $f\in C^*$ equals $\mu(1)\lambda$. For every right $C$-comodule $(V,\delta_V)$, the operator $(\mathrm{id}_V\otimes\lambda)\delta_V$, with $V\otimes\mathbb C$ identified with $V$, is an idempotent projection onto the subspace $\{v\in V\mid\delta_V(v)=v\otimes1\}$. This projection commutes with comodule morphisms. Under a surjective comodule morphism, every invariant vector has an invariant preimage.

**Proof plan.**

1. On $\mathbb C1$ the convolution identities follow from $\Delta(1)=1\otimes1$. On every other subcoalgebra the two convolutions vanish. Evaluating $\lambda\mu$ by the two integral identities gives uniqueness under normalization.
2. Coassociativity and the left integral identity show that every contraction of the coaction of an averaged vector agrees with that of $v\otimes1$, where $v$ is the averaged vector. Linear functionals separate tensors. A vector with coaction $v\otimes1$ is fixed by averaging since $\lambda(1)=1$.
3. Contraction by $\lambda$ commutes with a comodule morphism. For a surjective morphism, average any preimage of the given invariant vector. $\square$

**Scope.** The integral and the projection are algebraic and apply to arbitrary right comodules under the stated direct-sum hypothesis. [Januszewski, §2.1](https://arxiv.org/pdf/1604.04253)
