---
id: classical_fpp.rational_exterior_duality
title: Complementary exterior contraction on rational coinvariants
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.exterior_volume_boundary
- classical_fpp.compact_relative_chain_complex
- classical_fpp.rational_exterior_comodule
- classical_fpp.finite_pair_tensor_duality
- classical_fpp.complementary_exterior_duality
- classical_fpp.compact_coinvariant_averaging
source:
  spans:
  - artifact: proof-classicalfpp-compactexteriorcoinvariantduality
    locator: line 93, ClassicalFPP.RationalComodule.exteriorCoinvariantHomEquiv
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalExteriorDuality
  - ClassicalFPP.CompactExteriorCoinvariantDuality
  - ClassicalFPP.RationalInvariantHom
  - ClassicalFPP.CompactDeterminantContraction
  declarations:
  - ClassicalFPP.RationalComodule.exteriorPowerDualComodule
  - ClassicalFPP.RationalComodule.exteriorDeterminantDuality_colinear
  - ClassicalFPP.RationalComodule.exteriorCoinvariantDuality
  - ClassicalFPP.RationalComodule.invariantTensorHomEquiv
  - ClassicalFPP.RationalComodule.exteriorCoinvariantHomEquiv_mkQ
  - ClassicalFPP.LieCochain.compactDeterminantCochainEquiv
  - ClassicalFPP.LieCochain.compactDeterminantCochainEquiv_mkQ
  - ClassicalFPP.LieCochain.compactDeterminantBoundary
  - ClassicalFPP.LieCochain.compactDeterminantCochain_boundary
  - ClassicalFPP.RationalComodule.exteriorCoinvariantHomEquiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Complementary exterior contraction on rational coinvariants

**Statement.** Let $W$ be a finite-dimensional rational comodule over a commutative complex Hopf algebra whose complex points separate it. For $j+k=\dim_{\mathbb C} W$, the map
```math
\bigwedge^j W\otimes\left(\bigwedge^{j+k}W\right)^\vee
\longrightarrow \left(\bigwedge^k W\right)^\vee,\qquad
a\otimes\omega\longmapsto [y\mapsto\omega(a\wedge y)]
```
is an isomorphism of rational comodules. Here the superscript $\vee$ denotes the contragredient. Tensor the displayed map with an arbitrary rational coefficient comodule. When the coordinate algebra has an internal direct-sum decomposition into subcoalgebras with trivial summand $\mathbb C\,1$, this map and normalized averaging identify rational coinvariants of the source with rational invariants of the target. Evaluation of the dual tensor product identifies those invariants with rationally equivariant maps from the complementary exterior power to the coefficient comodule.

With a compatible skew bracket and coefficient action, let $\lambda_j$ denote the resulting map to alternating cochains in degree $m-j$. The boundary on the chain term uses the dual determinant coefficient action. On every rational coinvariant class the maps satisfy $\lambda_{j-1}\partial=(-1)^j d\lambda_j$ for $1\le j\le m$.

**Proof plan.**

1. Complementary exterior duality gives the underlying linear equivalence.
2. At an algebraic point $p$, the action on the dual is evaluation against the action of $p^{-1}$. Naturality of exterior multiplication gives the same evaluation on either side of the contraction map, since $p^{-1}p$ acts as the identity on the first exterior factor. Separation by algebraic points gives colinearity.
3. Tensoring with the coefficient comodule preserves the colinear isomorphism. Normalize the integral on the trivial summand and average to identify rational coinvariants with invariants. Evaluation then gives the colinear maps, with the contraction formula applied to the averaged representative.
4. The exterior boundary is colinear for the compatible bracket and coefficient action, so it commutes with normalized averaging. Apply the signed contraction identity to the averaged representative. $\square$

**Scope.** This is the signed comparison in exterior quotient coordinates. Identification with the full derived Bernstein complex and compatibility with the ambient Lie algebra action remain to be proved. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
