---
id: classical_fpp.result_3_11
title: Lemma 3.11 — Reordering at equal exponents
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_10
- classical_fpp.orthogonal_hermitian_restriction
- classical_fpp.section_three_reordering_specialization
- classical_fpp.section_three_compact_sorting
- classical_fpp.section_three_sorting_specialization
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 10, Lemma 3.11
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: 'An actual compact and enveloping sorting intertwiner gives an isometry of independently selected
    detecting spaces after lowest-type normalization; its values on the projected enveloping generators are
    proved. Compact invariance supplies the required orthogonality. For affine compact actions, spanning generating
    families and their polynomial Gram coefficients are constructed even when the selected submodules vary
    and the forms have no invariant extension to the whole induced representation. The equality-parameter theorem
    combines these facts: normalized regular sorting maps on the chosen stable submodules give the generic
    Gram identity, and polynomial specialization gives a selected isometry at the limiting parameter. The parabolic
    application supplies the regular sorting maps and their fixed unitary identification on the lowest type.'
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeSelectedSorting
  - ClassicalFPP.SectionThreeSortingSpecialization
  declarations:
  - ClassicalFPP.SectionThree.selected_sorting_isotypic_isometry
  - ClassicalFPP.SectionThree.selected_sorting_at_equality_of_affine_compact_families
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Reordering at equal exponents

**Statement.** Suppose each sorting operator and its inverse are regular and invertible on $U,\tau$, including at equal exponents, and preserve the tempered summand selected by $U$. After normalization on $U$, sorting identifies the quotient multiplicities and the signatures on $\tau$.

**Proof.**

1. Let $R_\tau$ be the reordering on the $\tau$-multiplicity space. Regularity of $R_\tau$ and $R_\tau^{-1}$ at equality gives $$H'_\tau=R_\tau^*H_\tau R_\tau,\qquad R_\tau(\operatorname{rad} H'_\tau)=\operatorname{rad} H_\tau.$$ The induced isometry on the quotients gives equal dimensions and equal positive and negative indices. $\square$

**Scope.** An actual compact and enveloping sorting intertwiner gives an isometry of independently selected detecting spaces after lowest-type normalization; its values on the projected enveloping generators are proved. Compact invariance supplies the required orthogonality. For affine compact actions, spanning generating families and their polynomial Gram coefficients are constructed even when the selected submodules vary and the forms have no invariant extension to the whole induced representation. The equality-parameter theorem combines these facts: normalized regular sorting maps on the chosen stable submodules give the generic Gram identity, and polynomial specialization gives a selected isometry at the limiting parameter. The parabolic application supplies the regular sorting maps and their fixed unitary identification on the lowest type.

**Existing declarations.** `ClassicalFPP.SectionThree.form_eq_of_enveloping_generation`, `ClassicalFPP.SectionThree.selected_sorting_isotypic_isometry`, `ClassicalFPP.SectionThree.selected_sorting_at_equality_of_affine_compact_families`, `ClassicalFPP.SectionThree.NormalizedSelectedCompactFamily.polynomial_generators`, `ClassicalFPP.SectionThree.exists_selected_compact_polynomial_generators`, `ClassicalFPP.SectionThree.compact_normalized_congruence_on_enveloping_span`, `ClassicalFPP.SectionThree.normalized_form_congruence_of_enveloping_generation`, `ClassicalFPP.SectionThree.selected_quotient_indices_of_generated_sorting`, `ClassicalFPP.SectionThree.selected_quotient_indices_at_regular_limit`, `ClassicalFPP.SectionThree.NormalizedSortingComparison.selected_quotient_indices_of_generating_sections`, `ClassicalFPP.SectionThree.selected_quotient_indices_at_limit`.

**Direct dependencies.** [[node:classical_fpp.result_3_10|Lemma 3.10]], [[node:classical_fpp.orthogonal_hermitian_restriction|Nondegenerate orthogonal summands and real rescaling]], [[node:classical_fpp.section_three_reordering_specialization|Specialization of normalized sorting on generating sections]], [[node:classical_fpp.section_three_compact_sorting|Compact normalization and the selected sorting comparison]], [[node:classical_fpp.section_three_sorting_specialization|Selected sorting at an equality parameter]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 10](../../../../paper/FPP_Classical_Revised.pdf#page=10) · [TeX source, line 492](../../../../paper/FPP_Classical_Revised.tex#L492).
