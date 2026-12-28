---
id: classical_fpp.relative_pair_coefficients
title: The relative cochain computation for compact multiplicities
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_pair_resolution
- classical_fpp.relative_pair_cohomology
- classical_fpp.zuckerman_compact_multiplicities
- classical_fpp.finite_pair_tensor_duality
- classical_fpp.lie_restriction_induction
- classical_fpp.full_compact_projectivity
source:
  spans:
  - artifact: proof-classicalfpp-pairtensorextcoherence
    locator: line 183, ClassicalFPP.LieCochain.relativePairExtIsoCohomology_precomp
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativePairCoefficients
  - ClassicalFPP.RelativePairTensorCoherence
  - ClassicalFPP.PairTensorExtCoherence
  declarations:
  - ClassicalFPP.LieCochain.relativePairProjectiveResolutionTensor
  - ClassicalFPP.LieCochain.relativePairProjectiveResolutionArbitrary
  - ClassicalFPP.LieCochain.relativePairArbitraryResolutionHom
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso_precomp
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso_naturality
  - ClassicalFPP.LieCochain.relativePairTensorResolutionHom
  - ClassicalFPP.LieCochain.zuckermanCompactHomIsoRelativeCohomology
  - ClassicalFPP.LieCochain.zuckermanCompactHomIsoRelativeCohomology_precomp
  - ClassicalFPP.LieCochain.zuckermanCompactHomIsoRelativeCohomology_naturality
  - ClassicalFPP.LieCochain.relativePairTensorResolutionAssocIso
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso_assoc
  - ClassicalFPP.LieCochain.relativePairTensorResolutionAssocIso_augmentation
  - ClassicalFPP.LieCochain.relativePairTensorResolutionAssocHom
  - ClassicalFPP.LieCochain.relativePairTensorResolutionAssocIso_ext
  - ClassicalFPP.LieCochain.relativePairTensorExtIso
  - ClassicalFPP.LieCochain.relativePairExtIsoCohomology
  - ClassicalFPP.LieCochain.relativePairTensorExtIso_cohomology
  - ClassicalFPP.Representations.tensorHomProjectiveExt_comparison
  - ClassicalFPP.LieCochain.relativePairTensorExtIso_canonical
  - ClassicalFPP.LieCochain.relativePairExtIsoCohomology_precomp
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The relative cochain computation for compact multiplicities

**Proposition.** Let $(\mathfrak h,H)\subseteq(\mathfrak k,H)$ be compatible algebraic pairs with finite-dimensional $\mathfrak k$. Assume that $\operatorname{Lie}(H)\to\mathfrak h$ is surjective and that the coordinate Hopf algebra of $H$ is separated by complex points and admits a normalized left integral. Let $V$ be any $(\mathfrak k,H)$-module. The standard relative resolution of the trivial module tensored with $V$, with the diagonal actions and augmentation to $V$, is a projective resolution of $V$.

**Proof.** Tensoring with $V$ is exact over $\mathbb C$, and the tensor of the trivial module with $V$ identifies with $V$. In degree $j$, the tensor identity for enveloping induction identifies the tensored term with induction from $(\mathfrak h,H)$ of $\bigwedge^j(\mathfrak k/\mathfrak h)\otimes V|_{\mathfrak h}$. The compact averaging argument makes this inducing coefficient projective, and enveloping induction preserves projectivity. This applies in every degree. For any morphism of coefficient modules, tensoring in each degree gives a map of the resolutions, compatible with their augmentations by naturality of scalar multiplication. $\square$

**Theorem.** Let $(\mathfrak k,H)\to(\mathfrak k,K)$ be a map of algebraic pairs at fixed finite-dimensional compact Lie algebra, where $K$ and $H$ are linearly reductive. Assume that the differential for $K$ maps onto $\mathfrak k$, and write $\mathfrak h$ for the image of the differential for $H$. Assume that the complex points of $H$ separate its coordinate algebra and that the adjoint actions and differentials are compatible with these inclusions. Let $\Gamma$ be the right adjoint to restriction $\operatorname{Res}$. For each $(\mathfrak k,H)$-module $V$, each finite-dimensional $(\mathfrak k,K)$-module $T$, and each $n\ge 0$, there is a complex linear isomorphism
$$
\operatorname{Hom}_K\!\left(T,R^n\Gamma(V)\right)
\cong
H^n\!\left(\mathfrak k,H;V\otimes(\operatorname{Res}T)^\vee\right).
$$
The right-hand side is the cohomology of the relative Chevalley–Eilenberg complex of rational $H$-intertwiners from the exterior powers of $\mathfrak k/\mathfrak h$.

**Proof.**

1. Tensor the standard relative resolution of the trivial module with $\operatorname{Res}T$. Exactness of the tensor functor and preservation of projectivity give a projective resolution of $\operatorname{Res}T$, using the scalar multiplication isomorphism in degree zero of the augmentation. The map obtained by tensoring with a morphism of finite-dimensional factors commutes in degree zero with these augmentations, by naturality of tensoring and scalar multiplication.
2. The tensor–Hom equivalences commute with precomposition by the resolution differentials. Thus equivariant Hom from the tensored resolution into $V$ is the relative Chevalley–Eilenberg complex for $V\otimes(\operatorname{Res}T)^\vee$. For a morphism $a$ of finite-dimensional tensor factors, the map obtained by precomposing on the equivariant Hom complexes is carried to the map of relative cochains induced by the coefficient morphism $1_V\otimes a^\vee$.
3. Apply the compact multiplicity formula for the derived Zuckerman functors. The calculation by an injective resolution commutes with precomposition. Both the injective and projective calculations carry this precomposition to the same map of Ext groups. Composing these identities with the relative cochain comparison proves naturality in the compact type. $\square$

**Proposition.** Let $(\mathfrak h,H)\subseteq(\mathfrak k,H)$ be compatible algebraic pairs with finite-dimensional $\mathfrak k$. Assume that the coordinate Hopf algebra of $H$ is linearly reductive and separated by complex points, that $\operatorname{Lie}(H)\to\mathfrak h$ is surjective, and that the inclusions, adjoint coactions, and their differentials are compatible. For all finite-dimensional $(\mathfrak k,H)$-modules $T$ and $U$, every $(\mathfrak k,H)$-module $V$, and every integer $n\geq0$, tensor transposition induces an isomorphism
$$
\operatorname{Ext}^n_{(\mathfrak k,H)}(T\otimes U,V)
\cong \operatorname{Ext}^n_{(\mathfrak k,H)}(T,V\otimes U^\vee).
$$
This isomorphism agrees with the relative-cohomology comparisons under the canonical identification
$$
(V\otimes U^\vee)\otimes T^\vee\cong V\otimes(T\otimes U)^\vee
$$
defined by the two tensor–Hom adjunctions. Successive tensor transpositions therefore agree with transposition in $T\otimes U$ as morphisms of the relative cochain complexes and on their cohomology.

**Proof.** Tensor the standard relative projective resolution of $T$ with $U$. Reassociation identifies this complex with the standard resolution of $T\otimes U$. The scalar identity $a(t\otimes u)=(at)\otimes u$ proves compatibility with the augmentations. Naturality of the projective-resolution computation of Ext identifies the two resulting maps to Ext. In every degree, successive tensor–Hom transpositions agree, by uniqueness of the right adjoint, with transposition in the product coefficient. The transpositions commute with precomposition by the resolution differentials. They therefore define an equality of cochain morphisms. Passing to cohomology proves the asserted isomorphism and its compatibility with the relative-cohomology comparison. $\square$

**Proposition.** Under the same hypotheses, the map on Ext induced by the relative projective tensor transposition is the map induced by the exact right adjoint $V\mapsto V\otimes U^\vee$, followed by precomposition with the degree-zero class of the adjunction unit. Moreover, precomposition in a finite-dimensional source module corresponds under the relative-cohomology isomorphism to applying the contragredient of that morphism to the coefficient.

**Proof.** The exact adjoint preserves projective objects because the tensor factor is finite dimensional. The projective computation of the Ext adjunction therefore applies to the tensored standard resolution. A morphism of finite-dimensional source modules induces a morphism of the augmented relative resolutions by applying it to the tensor factor. On the equivariant Hom complexes, tensor transposition carries precomposition with this morphism to the coefficient map given by its contragredient. The identification with Ext and passage to cohomology yield the two assertions. $\square$

**Scope.** The isomorphism and its naturality concern the compact multiplicities. Compatibility of the middle-degree Bernstein–Zuckerman comparison with the ambient Lie algebra action remains open. [Januszewski, §§1.4.4, 2.2](https://arxiv.org/pdf/1604.04253)
