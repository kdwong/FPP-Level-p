---
id: classical_fpp.result_6_4
title: Proposition 6.4 — Deformation of integral orthogonal residual lines
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_8
- classical_fpp.result_3_12
- classical_fpp.result_4_9
- classical_fpp.result_6_3
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 22, Proposition 6.4
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Actual exterior contraction and multiplication give nonzero tensors and annihilate the complementary
    tensor as required; independent axes prevent cancellation. Numerical local-degree bounds, strict inequalities
    along the entire ray, the sphere multiplier derivative, and sphere scalar regularity are proved. Harmonic-Schur
    projections, actual local compact restrictions, normalized intertwining operators, Hermiticity of the selected
    family, and ambient bottom-layer transfer remain open.
---

# Deformation of integral orthogonal residual lines

**Statement.** Take the standard module in [[node:classical_fpp.result_6_3|Lemma 6.3]] with nonnegative exponents and Hermitian selected quotient. Move the exponents $x_i$ of a nonempty set $I$ of real lines by the same $v\geq0$. If $d=0$ and $c$ is odd, leave a zero line fixed. Assume $x_i>d/2$ when $d>0$, $x_i+x_{i'}>1$ for distinct $i,i'\in I$, $x_i-z>1$ for every fixed line exponent $z$, and $x_i-y_a>(l_a+1)/2$ for every discrete series plane. Then [[node:classical_fpp.result_3_12|Theorem 3.12]] applies to an ambient bottom-layer first-level type.

**Proof plan.**

1. Contract at a moving odd axis if present, and otherwise wedge at a moving even axis. Check Hodge duality at middle height and the orthogonal vector rule, including the unchanged odd constituent.
2. Bound degrees on two real lines, on a line and plane, and at the sphere end; at the end the transition constant is $d/2$. Verify all complementary factors are injective.
3. Verify Hermiticity of the selected family, using the fixed axis in odd–odd signature.

**Verification required.** Actual exterior contraction and multiplication give nonzero tensors and annihilate the complementary tensor as required; independent axes prevent cancellation. Numerical local-degree bounds, strict inequalities along the entire ray, the sphere multiplier derivative, and sphere scalar regularity are proved. Harmonic-Schur projections, actual local compact restrictions, normalized intertwining operators, Hermiticity of the selected family, and ambient bottom-layer transfer remain open.

**Existing declarations.** `ClassicalFPP.SectionSix.exterior_basis_product_ne_zero`, `ClassicalFPP.SectionSix.exterior_insertion_ne_zero`, `ClassicalFPP.SectionSix.exterior_insertion_eq_zero`, `ClassicalFPP.SectionSix.exterior_contraction_eq_zero`, `ClassicalFPP.SectionSix.exterior_contraction_first_ne_zero`, `ClassicalFPP.SectionSix.exterior_operation_on_complementary_sum`, `ClassicalFPP.SectionSix.independent_axes_sum_ne_zero`, `ClassicalFPP.SectionSix.moving_line_bounds`, `ClassicalFPP.SectionSix.moving_sum_bound`, `ClassicalFPP.SectionSix.exchange_bounds_both_signs`, `ClassicalFPP.SectionSix.local_degree_bound`, `ClassicalFPP.SectionSix.two_line_degree_bound`, `ClassicalFPP.SectionSix.line_plane_degree_bound`, `ClassicalFPP.SectionSix.two_line_degrees`, `ClassicalFPP.SectionSix.line_plane_degrees`, `ClassicalFPP.SectionSix.sphereMultiplier_hasDerivAt`, `ClassicalFPP.SectionSix.sphere_end_half_sum`, `ClassicalFPP.SectionSix.sphere_normalized_scalar`, `ClassicalFPP.SectionSix.sphere_end_scalar`, `ClassicalFPP.SectionSix.moving_zero_constraints`, `ClassicalFPP.SectionSix.zero_off_typeD_hyperplanes`.

**Direct dependencies.** [[node:classical_fpp.result_2_4|External theorem 2.4]], [[node:classical_fpp.result_3_8|Remark 3.8]], [[node:classical_fpp.result_3_12|Theorem 3.12]], [[node:classical_fpp.result_4_9|Lemma 4.9]], [[node:classical_fpp.result_6_3|Lemma 6.3]], [[node:classical_fpp.section_six_proofs|Orthogonal contents, residual compact rows and exterior operations in Section 6]].

[Paper, p. 22](../../../../paper/FPP_Classical_Revised.pdf#page=22) · [TeX source, line 1217](../../../../paper/FPP_Classical_Revised.tex#L1217).
