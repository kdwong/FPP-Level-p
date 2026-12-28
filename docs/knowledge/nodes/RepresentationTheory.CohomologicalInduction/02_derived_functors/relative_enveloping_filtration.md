---
id: classical_fpp.relative_enveloping_filtration
title: The augmented relative enveloping chains and their PBW filtration
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_chain_coordinates
- classical_fpp.relative_lie_chain
source:
  spans:
  - artifact: proof-classicalfpp-relativepbwcoordinates
    locator: line 63, ClassicalFPP.relativePBWCoordinates_mem_filtration_iff
lean:
  repository: fpp
  modules:
  - ClassicalFPP.EnvelopingChainResolution
  - ClassicalFPP.EnvelopingChainFiltration
  - ClassicalFPP.PBWLeadingMultiplication
  - ClassicalFPP.RelativePBWCoordinates
  declarations:
  - ClassicalFPP.LieCochain.envelopingRelativeChainComplex
  - ClassicalFPP.LieCochain.relativeEnvelopingAugmentation_surjective
  - ClassicalFPP.LieCochain.relativeEnveloping_exact_zero
  - ClassicalFPP.LieCochain.bracketDifferential_enveloping_mem
  - ClassicalFPP.LieCochain.totalRelativeEnvelopingFiltration_mono
  - ClassicalFPP.LieCochain.totalRelativeEnvelopingFiltration_exhaustive
  - ClassicalFPP.LieCochain.totalRelativeEnvelopingBoundary_filtered
  - ClassicalFPP.orderedPBWMonomial_mul_generator_leading
  - ClassicalFPP.pbwBasis_mul_generator_leading
  - ClassicalFPP.relativePBWCoordinates_right_mul
  - ClassicalFPP.relativePBWCoordinates_mem_filtration_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The augmented relative enveloping chains and their PBW filtration

**Statement.** Let $\mathfrak h\subseteq\mathfrak a$ be a complex Lie subalgebra. Use $U(\mathfrak a)$ as the coefficient space of the relative chains, with $\mathfrak a$ acting by negative right multiplication. The augmentation to $\mathbb C$ is surjective and its kernel in degree zero is the image of the boundary in degree one. The filtration by the sum of exterior degree and Poincaré–Birkhoff–Witt coefficient degree is exhaustive and the relative boundary preserves it. For a chosen ordered basis of a vector space complement to $\mathfrak h$, relative Poincaré–Birkhoff–Witt coordinates identify $U(\mathfrak a)$ with finitely supported families in $U(\mathfrak h)$ indexed by the complement exponents. Right multiplication by $U(\mathfrak h)$ acts on each coefficient separately, and the filtration bound is the sum of the complement and subalgebra exponents. Right multiplication of an ordered complement monomial by one complement generator raises its exponent by one to leading order.

**Proof plan.**

1. Negative right multiplication is a Lie action. In degree one the boundary sends $x\otimes u$ to $ux$. Its image is stable under left multiplication. Induction on sums and products of the Lie generators and scalars shows that every enveloping algebra element differs from its scalar augmentation by an element of this image. The relative quotient gives the same exactness in degree zero.
2. The coefficient-action terms raise coefficient degree by at most one. The bracket terms leave the coefficient degree unchanged. Combining these bounds with the decrease in exterior degree proves preservation of the total filtration. Exhaustivity follows from the enveloping algebra filtration and passes to the relative terms.
3. An ordered basis adapted to the subalgebra places all complement generators before the subalgebra generators. The Poincaré–Birkhoff–Witt basis therefore groups into ordered complement monomials with subalgebra coefficients on their right. Associativity gives the componentwise right action, and the degrees of the two factors add.
4. The word obtained by adjoining a generator to an ordered monomial differs from its sorted word by terms of smaller degree. The commutator relation supplies this bound, and sorting adds one to the corresponding exponent. $\square$

**Scope.** The identification of the associated graded relative complex with a Koszul complex, and its positive-degree exactness, remain to be established. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
