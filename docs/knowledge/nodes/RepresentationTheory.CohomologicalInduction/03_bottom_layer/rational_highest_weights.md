---
id: classical_fpp.rational_highest_weights
title: Highest weights and lowest rational compact types
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_level_def
- classical_fpp.compact_type_exhaustion
- classical_fpp.lowest_type_existence
source:
  spans:
  - artifact: proof-classicalfpp-rationallowestexistence
    locator: line 14, ClassicalFPP.exists_lowest_rational_compact_type
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalLieAction
  - ClassicalFPP.RationalFirstLevel
  - ClassicalFPP.RationalLowestExistence
  declarations:
  - ClassicalFPP.tangent_convolution_mul
  - ClassicalFPP.tangentConvolution
  - ClassicalFPP.RationalComodule.lieAction
  - ClassicalFPP.CompactWeightData.exists_highestWeight
  - ClassicalFPP.exists_lowest_rational_compact_type
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Highest weights and lowest rational compact types

**Statement.** Let $D$ be the specified compact Cartan and positive-root data. Every rational compact type has a highest weight for $D$. Suppose a nonzero rational representation has only finitely many occurring highest-weight costs below each real bound. Then an occurring compact type minimizes the cost among all occurring highest weights.

**Proof plan.**

1. Evaluation at the identity identifies convolution of tangent functionals with composition of left-invariant derivations. Compose the resulting Lie homomorphism with the existing convolution action on a rational representation.
2. Apply the existing highest-vector theorem for the positive generalized-root subalgebra. Combine this theorem with occurrence of a compact type and the minimum theorem for finite bounded sets of cost values. $\square$

**Scope.** Highest-weight existence requires neither separation by points nor linear reductivity. This minimum theorem retains its explicit finiteness hypothesis. A separate checked lattice theorem now proves bounded finiteness from inclusion in an integral basis lattice; the concrete compact highest weights still require that inclusion.
