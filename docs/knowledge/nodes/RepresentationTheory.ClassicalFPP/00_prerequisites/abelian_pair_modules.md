---
id: classical_fpp.abelian_pair_modules
title: The abelian category of algebraic pair modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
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
  - ClassicalFPP.PairKernels
  - ClassicalFPP.PairProducts
  - SharedGK.Resolutions.Projectives
  - SharedGK.Resolutions.Injectives
  declarations:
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

**Definition.** Let $H=(\mathfrak g,K)$ be an [algebraic Harish–Chandra pair](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean#L209-L221). Thus $\mathfrak g$ is a finite-dimensional complex Lie algebra, $K$ is a complex reductive algebraic group acting on $\mathfrak g$ by automorphisms, and $\iota:\operatorname{Lie}(K)\hookrightarrow\mathfrak g$ is a $K$-equivariant embedding. The differential of the group action at $Y\in\operatorname{Lie}(K)$ is $\operatorname{ad}(\iota(Y))$. Write $\mathcal C(H)$ for the category of complex vector spaces with a rational $K$-action and a compatible $\mathfrak g$-action. Compatibility means that the action map $\mathfrak g\otimes V\to V$ is $K$-equivariant and the two infinitesimal actions of $\operatorname{Lie}(K)$ agree. A morphism is a complex-linear map commuting with the two actions. This category is `Langlands.HarishChandra.GK H`.

**Proposition.** The category $\mathcal C(H)$ is abelian. For each morphism $f:X\to Y$, its kernel and cokernel have underlying vector spaces $\ker f$ and $Y/f(X)$. A morphism is a monomorphism if and only if it is injective, and an epimorphism if and only if it is surjective.

**Proof.** By the [ABPTV construction of the category](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Category.lean#L130), $\mathcal C(H)$ is abelian. The [forgetful functor to complex vector spaces](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Exact.lean#L30-L52) is faithful and exact. It therefore preserves kernels and cokernels and reflects monomorphisms and epimorphisms. In particular, the kernel and cokernel of $f$ have the stated underlying spaces. Since a linear map is monic precisely when it is injective and epic precisely when it is surjective, both equivalences follow. $\square$

**Remark.** The unique $\mathbb C[K]$-coaction associated to the rational $K$-action gives an explicit formula for the induced actions on subquotients. The ambient category remains $\mathcal C(H)$ throughout the construction of resolutions.
