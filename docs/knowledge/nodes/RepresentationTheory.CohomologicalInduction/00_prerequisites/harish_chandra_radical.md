---
id: classical_fpp.harish_chandra_radical
title: Radicals of invariant Harish–Chandra forms
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.hc_module_def
- classical_fpp.separating_point_restriction
- classical_fpp.rational_isotypic_nondegeneracy
source:
  spans:
  - artifact: source-harish-chandra-radical
    locator: line 101, ClassicalFPP.ABPTV.InvariantHermitianForm.isotypic_nondegenerate
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Symplectic.Scalar
  declarations:
  - ClassicalFPP.ABPTV.InvariantHermitianForm.invariant_separatingLeft_of_irreducible
  - ClassicalFPP.ABPTV.InvariantHermitianForm.nondegenerate_of_irreducible
  - ClassicalFPP.ABPTV.InvariantHermitianForm.isotypic_nondegenerate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Radicals of invariant Harish–Chandra forms

**Statement.** Suppose a group of real points separates the complex compact coordinate algebra. Every nonzero invariant Hermitian form on an irreducible algebraic Harish–Chandra module is nondegenerate. If this group is compact Hausdorff and all coordinate functions are continuous, the form restricts nondegenerately to every full rational compact-type space.

**Proof plan.**

1. The radical is invariant under the real compact points. Separation makes the radical a rational subcomodule. Infinitesimal invariance makes the radical stable under the real Lie algebra, hence under its complexification.
2. Irreducibility makes the radical zero or the whole module. The latter possibility would make the form zero. Hermitian symmetry identifies the two radicals.
3. Apply nondegeneracy of full rational isotypic restrictions. $\square$

**Scope.** The form and irreducibility predicates are precisely those of the manuscript's algebraic Harish–Chandra modules. The hypotheses on real points are explicit; no cohomological-induction assertion is used.
