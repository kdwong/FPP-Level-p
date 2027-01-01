---
id: classical_fpp.result_3_6
title: Lemma 3.6 — Projecting the compact-picture action
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.parameter_affine
- classical_fpp.compact_section_evaluation
- classical_fpp.section_three_proofs
- classical_fpp.section_three_modular_normalization
- classical_fpp.section_three_parabolic_normalization
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 16, Lemma 3.6
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Lemma36
  - ClassicalFPP.SectionThreeOriginalCompactPicture
  - ClassicalFPP.SectionThreeParabolicNormalization
  - ClassicalFPP.CompactInducedLieAction
  - ClassicalFPP.IsotypicProjection
  - ClassicalFPP.SectionThreeCompactProjection
  declarations:
  - ClassicalFPP.SectionThree.lemma36
  - ClassicalFPP.NormalizedParabolic.exists_parameterCompactLieAction_with_evaluation
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_parabolic_decomposition
  - ClassicalFPP.NormalizedParabolic.normalized_inducing_apply_of_nilradical_weights
  - ClassicalFPP.NormalizedParabolic.compact_picture_evaluation_of_nilradical_weights
  - ClassicalFPP.CompactSections.compactInducedLieAction_section_formula
  - ClassicalFPP.hermitian_isotypic_projection_natural
  - ClassicalFPP.SectionThree.compact_isotypic_nonvanishing_iff
---

# 3.6 — Projecting the compact-picture action

**Statement.** Let $`S=I_P(\sigma,\nu)`$, $`U`$ a finite-dimensional $`K`$-module and $`\phi:U\to\sigma`$ a $`(K\cap M)`$-map. Put $`T_\phi(w)(k)=\phi(k^{-1}w)`$. Write
$`Y=Y_{\mathfrak m}+Y_{\mathfrak a}+Z-\theta Z`$, $`W_Y=Z+\theta Z`$ for $`Y\in\mathfrak p_0`$, $`Z\in\mathfrak n_0`$, and extend complex linearly. Let $`\rho_P`$ be the nilradical half-sum with multiplicities. Then
```math
\pi_\nu(Y)T_\phi(w)=T_{\Psi_\nu}(Y\otimes w),\qquad
\Psi_\nu(Y\otimes w)=-\phi(W_Yw)+\sigma(Y_{\mathfrak m})\phi(w)+
(\nu+\rho_P)(Y_{\mathfrak a})\phi(w).
```
For the full isotypic projection $`P_\tau`$, one has $`P_\tau T_{\Psi_\nu}=T_{\Psi_\nu}P_\tau`$, nonzero precisely when $`\Psi_\nu P_\tau\ne0`$.

**Proof.** Differentiate normalized equivariance at the identity using the displayed decomposition of $`Y`$. Translation by $`k`$ gives the formula at every compact point. Equivariance gives the projection identity and evaluation at $`1`$ detects the map. $`\square`$

## Lean verification

The compact action, affine dependence on the parameter, differential of the half-modular character and evaluation on the projected type are recorded separately.

**Lean.** [`lemma36`](../../../../../lean/AlgebraicFPP/Lemma36.lean#L51) · [`exists_parameterCompactLieAction_with_evaluation`](../../../../../lean/ClassicalFPP/SectionThreeOriginalCompactPicture.lean#L66) · [`halfModularCharacter_differential_of_parabolic_decomposition`](../../../../../lean/ClassicalFPP/SectionThreeParabolicNormalization.lean#L181) · [`normalized_inducing_apply_of_nilradical_weights`](../../../../../lean/ClassicalFPP/SectionThreeParabolicNormalization.lean#L245) · [`compact_picture_evaluation_of_nilradical_weights`](../../../../../lean/ClassicalFPP/SectionThreeParabolicNormalization.lean#L276) · [`compactInducedLieAction_section_formula`](../../../../../lean/ClassicalFPP/CompactInducedLieAction.lean#L92) · [`hermitian_isotypic_projection_natural`](../../../../../lean/ClassicalFPP/IsotypicProjection.lean#L99) · [`compact_isotypic_nonvanishing_iff`](../../../../../lean/ClassicalFPP/SectionThreeCompactProjection.lean#L12)
