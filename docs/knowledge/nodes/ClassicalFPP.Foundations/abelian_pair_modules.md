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
  - artifact: proof-classicalfpp-pairproducts
    locator: line 143, ClassicalFPP.GKModule.instAbelian
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairCategory
  - ClassicalFPP.RationalComoduleProduct
  - ClassicalFPP.PairKernels
  - ClassicalFPP.PairProducts
  - SharedGK.Evaluation
  - SharedGK.Resolutions
  - SharedGK.Injectives
  - SharedGK.Projectives
  declarations:
  - ClassicalFPP.GKModule.kernelInclusion_isLimit
  - ClassicalFPP.GKModule.cokernelProjection_isColimit
  - ClassicalFPP.GKModule.injective_of_mono
  - ClassicalFPP.GKModule.surjective_of_epi
  - ClassicalFPP.GKModule.instAbelian
  - ClassicalFPP.GKModule.presentation
  - Langlands.HarishChandra.GK.injectiveResolution
  - Langlands.HarishChandra.GK.projectiveResolution
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The abelian category of algebraic pair modules

**Identification of categories.** The abelian category of the algebraic pair $H$ is `Langlands.HarishChandra.GK H`. In a presentation by $\mathbb C[K]$, evaluation of the coaction leaves the Lie action and underlying vector space unchanged. A linear map commutes with the coaction if and only if it intertwines all elements of $K$. The inverse correspondence assigns to each rational action its unique coaction. Hence evaluation is an equivalence of categories and preserves kernels and cokernels. The following argument gives their explicit coordinate descriptions.

**Statement.** Fix an algebraic pair $(\mathfrak g,K)$. Its algebraic pair modules and equivariant linear maps form an abelian category. The kernels and cokernels have the underlying vector-space kernel and quotient by the image. A morphism is a monomorphism exactly when its underlying map is injective, and it is an epimorphism exactly when its underlying map is surjective.

**Proof plan.**

1. The equivariant linear maps form a complex vector subspace of the space of all linear maps. Composition is bilinear.
2. The simultaneous Lie and rational kernel and the quotient by the image exhibit the kernel and cokernel. Their universal properties follow from injectivity and surjectivity of the corresponding linear maps, which also allow one to test equivariance of the factorization.
3. A monomorphism forces the inclusion of its kernel to vanish. An epimorphism forces its cokernel projection to vanish. Thus every monomorphism is the kernel of its cokernel and every epimorphism is the cokernel of its kernel.
4. A binary product has the componentwise Lie action and coaction. The tensor product distributes over the direct product of the two underlying vector spaces. The two projections therefore determine the coaction and verify its identities. The zero pair module and binary products give finite products.

**Scope.** The abelian category contains all algebraic pair modules for the fixed pair. The terms of an injective resolution need only be algebraic pair modules.
