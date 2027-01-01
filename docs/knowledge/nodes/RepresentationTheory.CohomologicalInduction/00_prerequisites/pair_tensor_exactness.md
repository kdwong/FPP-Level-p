---
id: classical_fpp.pair_tensor_exactness
title: Exactness of tensoring algebraic pair modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.abelian_pair_modules
- classical_fpp.rational_point_separation
source:
  spans:
  - artifact: proof-classicalfpp-pairtrivialcoefficients
    locator: line 57, ClassicalFPP.Representations.trivialCoefficientTensorInsertion
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairComplex
  - ClassicalFPP.PairTensor
  - ClassicalFPP.PairTrivialCoefficients
  declarations:
  - ClassicalFPP.Representations.shortComplex_exact_iff_range
  - ClassicalFPP.Representations.tensorProduct
  - ClassicalFPP.Representations.tensorProduct_action_tmul
  - ClassicalFPP.Representations.tensorRight
  - ClassicalFPP.Representations.instPreservesHomologyTensorRight
  - ClassicalFPP.Representations.trivialCoefficientsFunctor
  - ClassicalFPP.Representations.trivialCoefficientTensorInsertion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exactness of tensoring algebraic pair modules

**Statement.** Let $(\mathfrak a,H)$ be an algebraic pair whose complex points separate the coordinate algebra of $H$. For pair modules $V$ and $T$, the tensor product $V\otimes_{\mathbb C}T$ carries the diagonal rational action and the Lie algebra action
```math
x(v\otimes t)=(xv)\otimes t+v\otimes(xt).
```
For every fixed $T$, the functor $V\mapsto V\otimes_{\mathbb C}T$ is exact.

**Proof plan.**

1. Differentiation of the rational tensor action gives the displayed product rule. Covariance under the rational group follows by testing the equality at complex points, where it follows from the covariance of each factor.
2. Exactness in the pair category is equivalent to equality of the underlying linear image and kernel. Tensoring over the field $\mathbb C$ preserves this equality. $\square$

**Scope.** Exactness applies to arbitrary algebraic pair modules under the stated separation hypothesis. It gives the exactness part of the construction of standard resolutions with coefficients. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)

**Lemma.** For every complex vector space $W$, the zero Lie action and the compact coaction $w\mapsto w\otimes1$ give $W$ the structure of an algebraic pair module, denoted $W_{\mathrm{triv}}$. For every $w\in W$ and every pair module $T$, the map $t\mapsto w\otimes t$ is a morphism $T\to W_{\mathrm{triv}}\otimes T$.

**Proof.** The derivative of the trivial coaction is zero since tangent functionals vanish on $1$. The zero action satisfies covariance. The tensor insertion intertwines the Lie actions by the displayed product rule. It intertwines the compact coactions because it commutes with evaluation at each complex point and those points separate the coordinate algebra. $\square$
