---
id: classical_fpp.complementary_exterior_duality
title: Determinant-twisted duality of complementary exterior powers
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-exteriorvolumeduality
    locator: line 209, ClassicalFPP.compactDualityExteriorTerm_eval
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExteriorVolumeDuality
  declarations:
  - ClassicalFPP.wedgeProduct
  - ClassicalFPP.wedgeProduct_natural
  - ClassicalFPP.exteriorDeterminantDuality
  - ClassicalFPP.exteriorDeterminantDuality_tmul
  - ClassicalFPP.compactDualityExteriorTerm
  - ClassicalFPP.compactDualityExteriorTerm_eval
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Determinant-twisted duality of complementary exterior powers

**Statement.** Let $W$ be a vector space of dimension $m=j+k$ over a field $F$, and set $D=\bigwedge^m W$. Exterior multiplication defines a canonical isomorphism
```math
\bigwedge^j W\otimes_F D^* \xrightarrow{\sim}
\left(\bigwedge^k W\right)^*,
\qquad x\otimes\omega\longmapsto[y\mapsto\omega(x\wedge y)].
```
For arbitrary $F$-vector spaces $C$ and $U$, tensoring this isomorphism and evaluating a dual tensor give
```math
 C\otimes_F\left((\bigwedge^j W\otimes_F D^*)\otimes_F U\right)
 \xrightarrow{\sim} C\otimes_F\,\mathrm{Hom}_F(\bigwedge^k W,U).
```
Contracting the first factor by $f\in C^*$ sends the image of $a\otimes((x\otimes\omega)\otimes v)$ to the map $y\mapsto f(a)\omega(x\wedge y)v$.

**Proof plan.**

1. Take an ordered basis of $W$. Each exterior basis vector pairs nontrivially with the basis vector indexed by the complementary subset. It pairs to zero with the other basis vectors in complementary degree, because the two index sets have a common element. Evaluation by a nonzero $\omega\in D^*$ therefore gives an injective linear map, and equality of dimensions gives bijectivity.
2. Since $D^*$ is one-dimensional, tensoring with $D^*$ gives the canonical map in the statement. The standard isomorphism $(\bigwedge^k W)^*\otimes_F U\simeq\mathrm{Hom}_F(\bigwedge^k W,U)$ gives the second map and its evaluation formula. Exterior multiplication commutes with linear maps because the induced map of exterior algebras preserves multiplication. $\square$

**Scope.** This is the comparison of the exterior terms as vector spaces. Equivariance and the comparison of relative Lie algebra differentials require separate proofs. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
