---
id: classical_fpp.compact_relative_chain_complex
title: The relative chain complex on rational compact coinvariants
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_chain_coordinates
- classical_fpp.relative_projected_boundary
- classical_fpp.rational_exterior_comodule
- classical_fpp.rational_point_separation
- classical_fpp.rational_pair_subquotients
- classical_fpp.compact_coinvariant_averaging
source:
  spans:
  - artifact: proof-classicalfpp-compactrelativechaincomplex
    locator: line 107, ClassicalFPP.LieCochain.compactRelativeAveraging_boundary
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactRelativeChainComplex
  - ClassicalFPP.RationalRelativeChain
  declarations:
  - ClassicalFPP.LieCochain.compactRelativeAbsoluteProjection
  - ClassicalFPP.LieCochain.compactRelativeAbsoluteProjection_surjective
  - ClassicalFPP.LieCochain.compactRelativeAbsoluteProjection_boundary
  - ClassicalFPP.LieCochain.rationalRelativeChainComodule
  - ClassicalFPP.LieCochain.relativeBoundary_colinear
  - ClassicalFPP.LieCochain.exteriorBoundary_colinear
  - ClassicalFPP.LieCochain.projectedAction_atPoint
  - ClassicalFPP.LieCochain.compactRelativeChainComplex
  - ClassicalFPP.LieCochain.compactRelativeAveraging
  - ClassicalFPP.LieCochain.compactRelativeAveraging_boundary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The relative chain complex on rational compact coinvariants

**Statement.** Let $B$ be a commutative complex Hopf algebra whose complex algebra homomorphisms separate elements, let $\mathfrak h\subseteq\mathfrak a$ be a complex Lie subalgebra, and let $U$ be an $\mathfrak a$-module. Suppose that $\mathfrak a$ and $U$ carry right $B$-coactions whose evaluations preserve $\mathfrak h$, the bracket, and the coefficient action. The diagonal coaction descends to the relative chains and the relative boundary is colinear. The exterior boundary before imposing the relative relations is also colinear. Given a colinear section of the Lie algebra quotient, its projected bracket and lifted coefficient action are equivariant at every algebraic point, so the corresponding exterior boundary is colinear as well. Thus taking rational compact coinvariants gives a chain complex. If $B$ is a direct sum of subcoalgebras with trivial summand $\mathbb C\,1$, normalized averaging identifies this complex with the invariant relative chains.

**Proof plan.**

1. The tensor product of the coactions on the exterior power and on $U$ evaluates to the diagonal action. Naturality of the exterior boundary and preservation of the relative relations under these evaluated actions give the rational quotient and its colinear boundary.
2. The boundary descends to the rational coinvariant quotient. The projection from the absolute chains is surjective and carries the absolute boundary to this quotient boundary. Its square vanishes on all quotient classes since the relative Lie algebra boundary squares to zero. Naturality of normalized averaging identifies this differential with the restriction of the relative boundary to the invariants. $\square$

**Scope.** These are relative chain complexes for compatible rational coefficients. Their identification with derived Bernstein functors and the comparison with relative cochains in complementary degrees are further assertions. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
