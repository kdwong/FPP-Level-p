---
id: classical_fpp.result_3_6
title: Lemma 3.6 — The projected action in the compact picture
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.parameter_affine
- classical_fpp.compact_section_evaluation
- classical_fpp.section_three_proofs
- classical_fpp.section_three_modular_normalization
- classical_fpp.section_three_parabolic_normalization
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 9, Lemma 3.6
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The normalized compact action is proved for arbitrary Levi Harish–Chandra modules. The general normalization
    theorem uses the prescribed smooth linear realization, Levi--unipotent product, actual conjugation action
    and nilradical weight basis. It derives the Haar determinant identity and the half-modular root sum, including
    all restricted-root multiplicities. Compact and derived Levi directions and the nontrivially graded nilradical
    contribute zero. The inducing differential and compact evaluation are assembled with this normalization,
    without an ambient split Cartan or semisimplicity hypothesis. The parabolic geometry and tangent decomposition
    are explicit data.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeOriginalCompactPicture
  - ClassicalFPP.SectionThreeParabolicNormalization
  - ClassicalFPP.SectionThreeCompactProjection
  declarations:
  - ClassicalFPP.NormalizedParabolic.exists_parameterCompactLieAction_with_evaluation
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_parabolic_decomposition
  - ClassicalFPP.NormalizedParabolic.normalized_inducing_apply_of_nilradical_weights
  - ClassicalFPP.NormalizedParabolic.compact_picture_evaluation_of_nilradical_weights
  - ClassicalFPP.CompactSections.compactInducedLieAction_section_formula
  - ClassicalFPP.hermitian_isotypic_projection_natural
  - ClassicalFPP.SectionThree.compact_isotypic_nonvanishing_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The projected action in the compact picture

**Statement.** Write $Y=Y_m+Y_a+Z-\theta Z$, $W_Y=Z+\theta Z$, and realize a compact type $U$ by $w(k)=\phi(k^{-1}w)$. If $T_\Psi(\zeta)(k)=\Psi(k^{-1}\zeta)$ then $\pi_\nu(Y)w=T_{\Psi_\nu}(Y\otimes w)$, where $$\Psi_\nu(Y\otimes w)=-\phi(W_Yw)+\sigma(Y_m)\phi(w)+(\nu+\rho_P)(Y_a)\phi(w).$$ For the $\tau$-isotypic projection, $P_\tau T_\Psi=T_\Psi P_\tau$ and $P_\tau T_\Psi\ne0$ if and only if $\Psi P_\tau\ne0$.

**Proof.**

1. In the Levi--unipotent product the conjugation Haar factor is the absolute determinant of its differential on the nilradical. A restricted-root basis gives the exponential of the root sum, with multiplicities. The split exponential is central in the Levi, so its Levi modular character is one. Thus the actual half-modular differential is $\rho_P$ on the split component. The scalar Lie character vanishes on the compact and derived Levi directions and on the nontrivially graded nilradical.
2. Differentiate the actual normalized character $\kappa\exp(\nu\log A)$ and the Levi action, then subtract the compact differential. This gives the stated evaluation formula and, by covariance, the full compact section.
3. Equivariance commutes with the full isotypic projections. Evaluation at the identity recovers $\Psi$ and detects whether the compact section is zero. $\square$

**Scope.** The normalized compact action is proved for arbitrary Levi Harish–Chandra modules. The general normalization theorem uses the prescribed smooth linear realization, Levi--unipotent product, actual conjugation action and nilradical weight basis. It derives the Haar determinant identity and the half-modular root sum, including all restricted-root multiplicities. Compact and derived Levi directions and the nontrivially graded nilradical contribute zero. The inducing differential and compact evaluation are assembled with this normalization, without an ambient split Cartan or semisimplicity hypothesis. The parabolic geometry and tangent decomposition are explicit data.

**Existing declarations.** `ClassicalFPP.CompactSections.normalized_compact_picture_evaluation`, `ClassicalFPP.NormalizedParabolic.exists_parameterCompactLieAction_with_evaluation`, `ClassicalFPP.NormalizedParabolic.normalizedParameterDifferential_apply`, `ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_eq_half_sum_of_weights`, `ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_parabolic_decomposition`, `ClassicalFPP.NormalizedParabolic.normalized_inducing_apply_of_nilradical_weights`, `ClassicalFPP.NormalizedParabolic.compact_picture_evaluation_of_nilradical_weights`, `ClassicalFPP.NormalizedParabolic.exists_affine_parameterCompactLieActions`, `ClassicalFPP.CompactSections.compactInducedLieAction_section_formula`, `ClassicalFPP.hermitian_isotypic_projection_natural`, `ClassicalFPP.SectionThree.compact_isotypic_nonvanishing_iff`.

**Direct dependencies.** [[node:classical_fpp.parameter_affine|Uniqueness and affine dependence of the original compact Lie actions]], [[node:classical_fpp.compact_section_evaluation|Compact sections and their evaluation isomorphism]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]], [[node:classical_fpp.section_three_modular_normalization|The modular differential and the half-sum of nilradical weights]], [[node:classical_fpp.section_three_parabolic_normalization|Nilradical weights and the normalized compact action]].

[Paper, p. 9](../../../../paper/FPP_Classical_Revised.pdf#page=9) · [TeX source, line 415](../../../../paper/FPP_Classical_Revised.tex#L415).
