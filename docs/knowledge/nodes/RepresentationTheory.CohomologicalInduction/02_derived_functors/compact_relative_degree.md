---
id: classical_fpp.compact_relative_degree
title: Dimension of the compact relative Lie algebra quotient
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.weakly_good_def
- classical_fpp.opposite_enveloping_comparison
- classical_fpp.compact_levi_grading
- classical_fpp.compact_lie_zuckerman
- classical_fpp.opposite_induced_grading
source:
  spans:
  - artifact: proof-classicalfpp-compactlevitangentdimension
    locator: line 116, ClassicalFPP.ProperThetaStableParabolic.finrank_compactLeviTangentQuotient
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicCompactDegree
  - ClassicalFPP.TangentHopfQuotient
  - ClassicalFPP.CompactLeviTangentDimension
  - ClassicalFPP.OppositeInducedCompactFiltration
  - ClassicalFPP.OppositeInducedFiniteMultiplicity
  - ClassicalFPP.CompactParabolicRadicalProjection
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalConjugation
  - ClassicalFPP.ProperThetaStableParabolic.finrank_compact_oppositeRadical
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviSubspace
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviRadicalDecomposition
  - ClassicalFPP.ProperThetaStableParabolic.finrank_compactLeviQuotient
  - ClassicalFPP.tangentFunctional_injective
  - ClassicalFPP.exists_tangentFunctional_descend
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviTangent_toSubmodule
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactLeviTangent_grading
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInducedFiltration_of_gradingIntertwiner
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInducedFiltration_of_compactMaps
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInduced_finiteMultiplicity
  - ClassicalFPP.ProperThetaStableParabolic.compactParabolicProjection
  - ClassicalFPP.ProperThetaStableParabolic.compactParabolicRadicalPart_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviTangent_le_compactParabolic
  - ClassicalFPP.ProperThetaStableParabolic.compactParabolicRadicalPart_eq_zero_of_tangent
  - ClassicalFPP.ProperThetaStableParabolic.oppositeLeviProjection_mem_compact
  - ClassicalFPP.ProperThetaStableParabolic.envelopingProjection_compact
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactEnvelopingAdjoint_preimage
  - ClassicalFPP.ProperThetaStableParabolic.finrank_compactLeviTangentQuotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Dimension of the compact relative Lie algebra quotient

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be the parabolic defined by a grading element in the imaginary compact Cartan. Write $\overline{\mathfrak u}$ for its opposite nilradical and $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. Then
```math
\dim_{\mathbb C}(\overline{\mathfrak u}\cap\mathfrak k)=S,
\qquad
\dim_{\mathbb C}\bigl(\mathfrak k/(\mathfrak l\cap\mathfrak k)\bigr)=2S.
```
The differentiated compact Levi subgroup has image $\mathfrak l\cap\mathfrak k$ in $\mathfrak k$. Thus its tangent quotient in $\mathfrak k$ also has dimension $2S$. In particular, the parabolic grading element is the image of a tangent vector of the compact Levi subgroup.

**Proof plan.**

1. Real conjugation exchanges the two nilradicals and preserves $\mathfrak k$. It induces a real linear isomorphism between their compact intersections. Division of both real dimensions by two gives the first equality.
2. The complex extension of $(1+\theta)/2$ projects onto $\mathfrak k$. It commutes with the adjoint action of the grading element because that element is fixed by $\theta$. It therefore preserves the sum of eigenspaces of each of the three signs. Applying the projection to the parabolic decomposition gives the direct sum of $\mathfrak l\cap\mathfrak k$, $\mathfrak u\cap\mathfrak k$, and $\overline{\mathfrak u}\cap\mathfrak k$. The disjointness follows from independence of the grading eigenspaces.
3. Taking dimensions and subtracting the dimension of $\mathfrak l\cap\mathfrak k$ gives $2S$.
4. The compact Levi subgroup fixes the grading element. Conversely, an element of $\mathfrak k$ commuting with that element is represented by a tangent functional on the ambient compact coordinate algebra. Differentiating the defining stabilizer equations shows that this functional vanishes on their generators. The counit vanishes on the stabilizer ideal, so the derivation identity gives vanishing on the entire ideal. The resulting functional descends to the compact Levi coordinate quotient and represents the given tangent vector. $\square$

**Corollary.** Suppose the grading element acts by a scalar on a Levi module. For each fixed finite-dimensional rational representation of the compact Levi subgroup, the images of all equivariant maps into opposite induction lie in a common bounded part of its enveloping filtration.

**Proof.** The grading element belongs to the differentiated compact Levi subgroup. Consequently the characteristic polynomial of its action on the source annihilates all such images. A nonzero Poincaré–Birkhoff–Witt coordinate of an image can therefore occur only at a root of that polynomial. This bounds the real grading shift and hence the degree of every coordinate in the enveloping filtration. $\square$

If the inducing module has finite compact multiplicities, then opposite induction has finite multiplicities for the compact Levi. For a fixed compact source, place its common bounded enveloping piece in a finite-dimensional rational submodule of the enveloping algebra. Tensor this submodule with the inducing module and project to opposite induction. The image contains every equivariant map from the fixed compact source. A normalized integral gives a colinear section on that image. Finite-dimensional tensor–Hom reciprocity then bounds the space of maps into the image.

The two opposite Levi retractions preserve the compact Lie algebra. The compact Cartan projector preserves the grading summands, so the positive parabolic retraction preserves the compact subalgebra. Conjugation gives the corresponding assertion for the opposite parabolic. The ambient enveloping projection restricts to the compact parabolic projection by naturality. The ambient Hermitian adjoint preserves the image of the compact enveloping algebra, since real conjugation preserves $\mathfrak k$ and adjunction reverses products.

**Scope.** The equality with the differentiated compact Levi is proved using derivations of the coordinate Hopf algebras. [Knapp–Vogan, Theorem 0.44](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

The compact parabolic radical component is the difference between the identity and the compact Levi retraction. It is a retraction of the compact positive nilradical inclusion and annihilates the differentiated compact Levi. The latter is contained in the compact parabolic. These identities give the complementary linear projections used to extend horizontal mixed cochains.
