---
id: classical_fpp.compact_coinvariant_averaging
title: Algebraic averaging identifies rational coinvariants and invariants
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_integral
- classical_fpp.compact_hecke_comodule
source:
  spans:
  - artifact: proof-classicalfpp-compactcoinvariantexactness
    locator: line 19, ClassicalFPP.CompactHecke.coinvariantMap_exact
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactCoinvariants
  - ClassicalFPP.CompactCoinvariantExactness
  - ClassicalFPP.CompactHomAveraging
  declarations:
  - ClassicalFPP.CompactHecke.coinvariantRelations
  - ClassicalFPP.CompactHecke.coinvariantRelations_le_ker_iff_coact
  - ClassicalFPP.CompactHecke.coinvariantRelations_eq_ker_average
  - ClassicalFPP.CompactHecke.coinvariantsEquivInvariants
  - ClassicalFPP.CompactHecke.coinvariantsEquivInvariants_natural
  - ClassicalFPP.CompactHecke.coinvariantMap_exact
  - ClassicalFPP.CompactHecke.exists_invariant_preimage_of_mem_range
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic averaging identifies rational coinvariants and invariants

**Statement.** Let $C$ be a commutative Hopf algebra over $\mathbb C$ with a direct sum decomposition into subcoalgebras whose trivial summand is $\mathbb C\,1$. Let $V$ be a right $C$-comodule with coaction $\delta$. For $f\in C^*=\operatorname{Hom}_{\mathbb C}(C,\mathbb C)$, set $T_f=(1_V\otimes f)\delta$, using $V\otimes_{\mathbb C}\mathbb C\simeq V$. The coinvariant quotient is the quotient of $V$ by the span of all $T_fv-f(1)v$. Averaging by the normalized integral $\lambda_0$ induces a natural isomorphism from this quotient onto $\{v\in V:\delta(v)=v\otimes 1\}$.

**Proof plan.**

1. The relation $\lambda_0*f=f(1)\lambda_0$ shows that the averaging projection $T_{\lambda_0}$ annihilates the indicated span. If $T_{\lambda_0}v=0$, then $-v=T_{\lambda_0}v-\lambda_0(1)v$ belongs to the span. Hence this span is the kernel of averaging.
2. The left integral identity shows that the image of averaging consists of invariant vectors, and normalization gives the identity on invariants. Naturality follows by applying the comodule homomorphism identity to $\lambda_0$. $\square$

**Scope.** Coinvariants preserve exactness of sequences of rational comodules under these hypotheses. Indeed, for a cycle in the invariant subspace of the middle term, average any preimage in the preceding term. Naturality and normalization show that its image is the original cycle. Its use in the compact relative complex requires equivariance of the relative boundary.

If complex algebraic points separate the coordinate algebra, any normalized left integral gives a colinear generalized inverse of a colinear linear map. Consequently, every invariant vector in the image of such a map has an invariant preimage. Applied to a colinear cochain differential, this produces invariant primitives for invariant cocycles that are ordinary coboundaries.
