---
id: classical_fpp.weak_pair_hecke_algebra
title: The ordered Hecke algebra of a weak pair
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_algebra
- classical_fpp.rational_enveloping_projection
source:
  spans:
  - artifact: proof-classicalfpp-weakhecke
    locator: line 129, ClassicalFPP.PairHecke.tensorEquiv
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HeckeOperators
  - ClassicalFPP.WeakHecke
  declarations:
  - ClassicalFPP.HeckeOperators.ordered_mul_apply
  - ClassicalFPP.PairHecke.weakAlgebra
  - ClassicalFPP.PairHecke.ofTensor_mul
  - ClassicalFPP.PairHecke.exists_right_localUnit
  - ClassicalFPP.PairHecke.tensorEquiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordered Hecke algebra of a weak pair

**Statement.** Let $(\mathfrak g,K)$ be an algebraic pair. Suppose that its coordinate Hopf algebra $C$ is an internal direct sum of finite-dimensional subcoalgebras and that the adjoint coaction on $\mathfrak g$ preserves the Lie bracket. Write $\mathcal R(K)$ for the convolution algebra of compact functionals. The weak-pair Hecke algebra has underlying vector space $U(\mathfrak g)\otimes_{\mathbb C}\mathcal R(K)$, with multiplication determined by the adjoint coaction on $U(\mathfrak g)$. The compact idempotents $1\otimes e$ give a directed family of right local identities.

**Proof plan.**

**(1)** Let $\delta(v)=\sum_i v_i\otimes a_i$ be the adjoint coaction on $U(\mathfrak g)$, and set $(af)(b)=f(ab)$. On the tensor product define
```math
T_{u,f}(v\otimes g)=\sum_i uv_i\otimes((a_i f)*g).
```
Coassociativity and the multiplication identities for coefficient functionals show that composition of such operators preserves their linear span.

**(2)** Given a tensor $x$, choose $e$ to be a common right identity for the finitely many convolution functionals in a pure-tensor expansion of $x$. Then $T_x(1\otimes e)=x$. Evaluation in this way proves injectivity of $x\mapsto T_x$ and identifies the product of tensors with composition of the corresponding operators. It also gives the asserted right local identities. $\square$

**Scope.** The construction uses the stated decomposition and bracket compatibility. The Hecke algebra of the pair is obtained by imposing the additional relation identifying the infinitesimal compact actions. [Januszewski, §1.3](https://arxiv.org/pdf/1604.04253)
