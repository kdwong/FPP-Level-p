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
    locator: line 143, ClassicalFPP.PairModule.instAbelian
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairCategory
  - ClassicalFPP.RationalComoduleProduct
  - ClassicalFPP.PairKernels
  - ClassicalFPP.PairProducts
  declarations:
  - ClassicalFPP.PairModule.kernelInclusion_isLimit
  - ClassicalFPP.PairModule.cokernelProjection_isColimit
  - ClassicalFPP.PairModule.injective_of_mono
  - ClassicalFPP.PairModule.surjective_of_epi
  - ClassicalFPP.PairModule.instAbelian
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The abelian category of algebraic pair modules

**Statement.** Fix an algebraic pair $(\mathfrak g,K)$. Its algebraic pair modules and equivariant linear maps form an abelian category. The kernels and cokernels have the underlying vector-space kernel and quotient by the image. A morphism is a monomorphism exactly when its underlying map is injective, and it is an epimorphism exactly when its underlying map is surjective.

**Proof plan.**

1. The equivariant linear maps form a complex vector subspace of the space of all linear maps. Composition is bilinear.
2. The simultaneous Lie and rational kernel and the quotient by the image exhibit the kernel and cokernel. Their universal properties follow from injectivity and surjectivity of the corresponding linear maps, which also allow one to test equivariance of the factorization.
3. A monomorphism forces the inclusion of its kernel to vanish. An epimorphism forces its cokernel projection to vanish. Thus every monomorphism is the kernel of its cokernel and every epimorphism is the cokernel of its kernel.
4. A binary product has the componentwise Lie action and coaction. The tensor product distributes over the direct product of the two underlying vector spaces. The two projections therefore determine the coaction and verify its identities. The zero pair module and binary products give finite products.

**Scope.** The abelian category contains all algebraic pair modules for the fixed pair. The terms of an injective resolution need only be algebraic pair modules.
