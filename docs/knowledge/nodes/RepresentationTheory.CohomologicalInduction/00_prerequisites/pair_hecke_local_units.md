---
id: classical_fpp.pair_hecke_local_units
title: Compact left local identities in the Hecke algebra
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_algebra
- classical_fpp.weak_pair_hecke_algebra
- classical_fpp.pair_hecke_algebra
- classical_fpp.finite_pair_tensor_duality
source:
  spans:
  - artifact: proof-classicalfpp-pairtensorlocalunit
    locator: line 31, ClassicalFPP.PairHecke.hasCommonCompactUnit_trivialTensor_tensor
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHecke
  - ClassicalFPP.CompactHeckeAction
  - ClassicalFPP.PairHeckeLocalUnits
  - ClassicalFPP.PairTensorLocalUnit
  - ClassicalFPP.TrivialCompactLocalUnit
  declarations:
  - ClassicalFPP.CompactHecke.mul_eq_of_left_eq_on
  - ClassicalFPP.CompactHecke.localUnit_eventually_counit
  - ClassicalFPP.PairHecke.exists_weak_mul_tmul_left
  - ClassicalFPP.PairHecke.exists_mul_tmul_left
  - ClassicalFPP.PairHecke.exists_weak_left_localUnit
  - ClassicalFPP.PairHecke.exists_left_localUnit
  - ClassicalFPP.PairHecke.hasCommonCompactUnit_of_iso
  - ClassicalFPP.PairHecke.hasCommonCompactUnit_trivial
  - ClassicalFPP.PairHecke.hasCommonCompactUnit_trivialTensor_tensor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact left local identities in the Hecke algebra

**Statement.** Let $(\mathfrak g,K)$ be an algebraic pair satisfying the hypotheses of the ordered Hecke construction. For each finite set $t$ of compact coordinate coalgebra summands, let $e_t$ denote the counit on those summands, extended by zero on all other summands. For every element $x$ of the ordered Hecke algebra, there is a finite set $s$ such that $(1\otimes e_t)x=x$ for every $t\supseteq s$. More generally, for any enveloping elements $u,v$ and compact functional $f$, the product $(u\otimes e_t)(v\otimes f)$ equals $uv\otimes f$ for all sufficiently large $t$. Both assertions hold in the differential quotient.

The existence of a compact local identity fixing an entire pair module is invariant under pair isomorphisms. Such an identity exists for a finite-dimensional module and for its tensor product with an arbitrary trivial coefficient module. Reassociation therefore gives a common identity for successive finite-dimensional tensor factors with an arbitrary trivial coefficient.

**Proof plan.**

1. For a coordinate $a$ and a compact functional $f$ with finite support, consider the sum of the images under multiplication by $a$ of the supporting coalgebra summands. This sum is finite-dimensional. On it, $e_t$ agrees with the counit for all sufficiently large $t$. On each supporting summand, the coefficient functional $b\mapsto e_t(ab)$ therefore equals $\varepsilon(a)\varepsilon(b)$, where $\varepsilon$ denotes the counit. It follows that $(ae_t)*f=\varepsilon(a)f$.
2. Write the adjoint coaction on an enveloping element as $\delta(u)=\sum_i u_i\otimes a_i$. For all sufficiently large $t$, the product $(1\otimes e_t)(u\otimes f)$ equals $\sum_i u_i\otimes\varepsilon(a_i)f=u\otimes f$ by the counit identity. Taking a union of finite sets gives the result for every ordered tensor. Projection gives the result in the differential quotient. $\square$

**Scope.** These left identities act on the regular left module of the larger Hecke algebra. They give the local identities on the balanced tensor product defining Bernstein induction. [Januszewski, §§1.3–1.4](https://arxiv.org/pdf/1604.04253)
