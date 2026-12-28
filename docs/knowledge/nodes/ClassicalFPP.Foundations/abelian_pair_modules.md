---
id: classical_fpp.abelian_pair_modules
title: The abelian category of algebraic pair modules
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.algebraic_cohomology_def
- classical_fpp.rational_pair_subquotients
source:
  spans:
  - artifact: proof-sharedgk-basic
    locator: line 84, ClassicalFPP.Representations
  - artifact: proof-classicalfpp-pairproducts
    locator: line 45, ClassicalFPP.Representations.productPair
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairCategory
  - ClassicalFPP.RationalComoduleProduct
  - ClassicalFPP.PairKernels
  - ClassicalFPP.PairProducts
  - SharedGK.Basic
  - SharedGK.Resolutions
  - SharedGK.Injectives
  - SharedGK.Projectives
  declarations:
  - Langlands.HarishChandra.instAbelianGK
  - ClassicalFPP.Representations.kernelInclusion_isLimit
  - ClassicalFPP.Representations.cokernelProjection_isColimit
  - ClassicalFPP.Representations.injective_of_mono
  - ClassicalFPP.Representations.surjective_of_epi
  - ClassicalFPP.Representations.productPair
  - Langlands.HarishChandra.GK.inducedPresentation
  - Langlands.HarishChandra.GK.injectiveResolution
  - Langlands.HarishChandra.GK.projectiveResolution
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The abelian category of algebraic pair modules

**Definition.** Let $H=(\mathfrak g,K)$ be a Harish–Chandra pair. Write $\mathcal C(H)$ for the category of complex vector spaces with a rational $K$-action and a compatible $\mathfrak g$-action. Compatibility means that the action map $\mathfrak g\otimes V\to V$ is $K$-equivariant and the two infinitesimal actions of $\operatorname{Lie}(K)$ agree. A morphism is a complex-linear map commuting with the two actions. This category is `Langlands.HarishChandra.GK H`.

**Proposition.** The category $\mathcal C(H)$ is abelian. For each morphism $f:X\to Y$, its kernel and cokernel have underlying vector spaces $\ker f$ and $Y/f(X)$. A morphism is a monomorphism if and only if it is injective, and an epimorphism if and only if it is surjective.

**Proof.** Both actions preserve $\ker f$ and $f(X)$. Restriction to a stable subspace and passage to a quotient preserve rationality and the two compatibility conditions. The induced actions therefore define objects of $\mathcal C(H)$. The vector-space kernel and cokernel satisfy the required universal properties because the unique induced linear maps intertwine both actions. Thus a morphism is monic precisely when its kernel is zero, and epic precisely when its cokernel is zero.

The zero vector space and finite direct sums with the componentwise actions give a zero object and finite biproducts. The natural bijection $X/\ker f\to f(X)$ intertwines both actions. Its inverse also intertwines both actions, so the canonical morphism from coimage to image is an isomorphism. This proves the assertion. $\square$

**Remark.** The unique $\mathbb C[K]$-coaction associated to the rational $K$-action gives an explicit formula for the induced actions on subquotients. The ambient category remains $\mathcal C(H)$ throughout the construction of resolutions.
