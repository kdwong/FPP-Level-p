---
id: classical_fpp.invariant_form_uniqueness
title: Uniqueness of invariant Hermitian forms
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.harish_chandra_radical
- classical_fpp.compact_type_exhaustion
- classical_fpp.rational_isotypic_nondegeneracy
- classical_fpp.rational_isotypic_evaluation
source:
  spans:
  - artifact: source-invariant-form-uniqueness
    locator: line 111, ClassicalFPP.ABPTV.InvariantHermitianForm.exists_nonzero_real_scalar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactOrthogonality
  - ClassicalFPP.HermitianComparison
  - AlgebraicFPP.Symplectic.Scalar
  declarations:
  - ClassicalFPP.sesquilinearRiesz
  - ClassicalFPP.exists_sesquilinear_scalar_kernel
  - ClassicalFPP.scalar_real_of_hermitian
  - ClassicalFPP.ABPTV.InvariantHermitianForm.exists_nonzero_real_scalar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniqueness of invariant Hermitian forms

**Statement.** Let $X$ be an irreducible admissible algebraic Harish–Chandra module. Suppose a compact Hausdorff group of real points separates its complex compact coordinate algebra and all coordinate functions are continuous. For every pair of nonzero invariant Hermitian forms $H,G$ on $X$, there exists $r\in\mathbb R\setminus\{0\}$ such that $G=rH$.

**Proof plan.**

1. Choose an occurring compact type. Its full isotypic space $S$ is nonzero and finite-dimensional, and the restriction of $H$ to $S$ is nondegenerate. The comparison of the two restricted forms has an eigenvalue over $\mathbb C$. Thus some complex linear combination of the restricted forms has a nonzero radical vector.
2. A complementary compact subrepresentation is orthogonal to $S$ for both forms. The same vector therefore belongs to the radical of the corresponding invariant sesquilinear form on $X$.
3. The radical is rational and Lie-stable. Irreducibility makes the linear combination zero. Hermitian symmetry forces its scalar to be real; nonvanishing of $G$ makes the scalar nonzero. $\square$

**Scope.** The ambient module may be infinite-dimensional. The forms and irreducibility predicate are the manuscript's original algebraic definitions. No definiteness assumption or cohomological-induction assertion enters the proof.
