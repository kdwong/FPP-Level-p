---
id: classical_fpp.first_level_form_restriction
title: Nondegeneracy and real rescaling on the first noncompact level
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_level_def
- classical_fpp.rational_isotypic_nondegeneracy
- classical_fpp.compact_type_exhaustion
- classical_fpp.orthogonal_hermitian_restriction
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1 and the normalization in Hypothesis 2.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.IsotypicSums
  - ClassicalFPP.HarishChandraForms
  declarations:
  - ClassicalFPP.CompactType.isotypic_sum_nondegenerate_of_compactPoints
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm.firstNoncompactLevel_nondegenerate
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm.firstNoncompactLevel_positive_after_rescaling
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nondegeneracy and real rescaling on the first noncompact level

**Statement.** Suppose a rational representation admits separating compact points with continuous coordinate functions. Every nondegenerate invariant Hermitian form restricts nondegenerately to every sum of full rational compact-type spaces. In particular, a nondegenerate invariant Harish–Chandra form is nondegenerate on the first noncompact level. If this restriction is not indefinite, one nonzero real rescaling makes the restriction positive definite.

**Proof plan.**

1. The selected sum is a rational subrepresentation and has a compact-invariant complement. A quotient of this complement of any selected irreducible type would split, contradicting disjointness from the full isotypic space. The Riesz correspondence therefore makes the complement orthogonal to each selected full isotypic space and hence to their sum.
2. Nondegeneracy on the whole representation gives nondegeneracy on this orthogonal summand. Apply the verified rescaling theorem for nondegenerate Hermitian forms without opposite signs. $\square$

**Scope.** All lowest-type ties and all occurring tensor neighbours are retained by the actual first-level definition. No finite multiplicity or finite selection assumption is needed for nondegeneracy. Highest-weight existence and the concrete compact-point hypotheses are separate prerequisites.
