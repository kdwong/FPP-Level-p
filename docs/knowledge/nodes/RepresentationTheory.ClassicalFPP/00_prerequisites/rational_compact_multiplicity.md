---
id: classical_fpp.rational_compact_multiplicity
title: Exactness and evaluation for rational compact multiplicities
kind: lemma
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_pair_subquotients
- classical_fpp.rational_level_def
source:
  spans:
  - artifact: proof-classicalfpp-compactmultiplicity
    locator: line 121, ClassicalFPP.CompactType.evaluation_range
lean:
  repository: fpp
  modules:
  - SharedGK.Subquotients.Multiplicities
  - ClassicalFPP.CompactMultiplicity
  declarations:
  - ClassicalFPP.RationalComodule.factorsThroughKernel_iff
  - ClassicalFPP.RationalComodule.kernel_postcomp_injective
  - ClassicalFPP.RationalComodule.postcomp_surjective_of_finite_splittings
  - ClassicalFPP.CompactType.evaluation_range
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exactness and evaluation for rational compact multiplicities

**Statement.** Let $U$ be a right comodule for the compact coordinate algebra. The functor $\operatorname{Hom}_K(U,-)$ preserves kernels. For finite-dimensional $U$, it also preserves a surjection if the restriction of the surjection to each finite-dimensional rational submodule splits over its image. For an irreducible rational compact type, the image of tensor evaluation is the full isotypic space.

**Proof plan.**

1. Factor a morphism killed by the next map through its rational kernel. For surjectivity, lift the image of a basis of $U$, place the finitely many lifts in a finite-dimensional subcomodule, and use the given section. The range of tensor evaluation is the sum of the ranges of the individual rational morphisms.

**Scope.** The morphisms are equivariant for the entire coordinate algebra. The full evaluation equivalence at arbitrary multiplicity and the isotypic direct sum under linear reductivity are verified separately. Establishing the compact group hypotheses remains part of the concrete specialization.
