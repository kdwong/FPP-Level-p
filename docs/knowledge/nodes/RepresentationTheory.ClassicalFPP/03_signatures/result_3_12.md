---
id: classical_fpp.result_3_12
title: Theorem 3.12 — Deformation and transfer to the first level (application to Theorem 1.1)
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.result_3_6
- classical_fpp.result_3_10
- classical_fpp.result_3_11
- classical_fpp.compact
- classical_fpp.image_core
- classical_fpp.langlands_image_algebra
- classical_fpp.matrix
- classical_fpp.deformation_negative_witness
- classical_fpp.first_level_core
- classical_fpp.parameter_affine
- classical_fpp.section_three_proofs
- classical_fpp.section_three_selected_image
- classical_fpp.section_three_local_factors
- classical_fpp.section_three_tensor_transfer
- classical_fpp.section_three_normalized_deformation
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 19, Theorem 3.12
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Theorem312
  - ClassicalFPP.SectionThreeNormalizedDeformation
  - ClassicalFPP.SectionThreeCentralFactor
  - ClassicalFPP.SectionThreeLocalFactors
  - ClassicalFPP.SectionThreeLeviProductTransfer
  declarations:
  - ClassicalFPP.SectionThree.theorem312
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_transfer_of_levi_product
  - ClassicalFPP.SectionThree.standardIntertwiner_on_multiplicity_constant_of_central_integral
  - ClassicalFPP.SectionThree.StandardIntertwinerFactorization.multiplicity_injective_of_local
  - ClassicalFPP.SectionThree.LeviProductPresentation.spectator_slice
---

# 3.12 — Deformation and transfer to the first level

**Statement in the manuscript.** Write $`Z=Z_{\mathrm{res}}\boxtimes Z_u`$ as in [Theorem 2.3](../../../paper/02.md#L35), with fixed unitary-group factors $`Z_u`$. On the residual factor take $`S(v)=I_P(\sigma,\nu_0+vz)`$ in a common compact picture for $`v\geq0`$, with $`\nu_0,z`$ real. Assume the following conditions of pp. 18–19.

1. **(D1)** The lowest residual type $`U`$ occurs once in $`S(v)`$. Its irreducible constituent $`J(v)`$ satisfies $`J(0)=Z_{\mathrm{res}}`$.
2. **(D2)** On the selected tempered summand the standard operator is nonzero on $`U`$ and factors, up to the changes in [Lemma 3.11](../../../paper/03.md#L132), as $`C(v)B(v)`$. The internal operator $`B(v)`$ is on a Levi with fixed remaining data and central twist $`vz`$. The multiplicity spaces and internal summands are fixed, including at equal parameters.
3. **(D3)** Every $`J(v)`$ is Hermitian.
4. **(D4)** For some $`\tau\subset U\otimes\mathfrak p_{\mathrm{res}}`$, the map $`\Phi_z(Y\otimes w)=z(Y_{\mathfrak a})\phi(w)`$ satisfies $`\Phi_zP_\tau\ne0`$.
5. **(D5)** Each rank-one factor of $`C(v)`$ is regular and injective on every compact type contributing to $`\tau`$ at that step.

Normalize positively on $`U`$. Then $`q_{J(0)}(\tau)>0`$. Extend $`\Delta=\mathrm{hw}(\tau)-\mathrm{hw}(U)`$ by zero on the other Levi factors. For the corresponding lowest type $`\mu`$ of $`X`$, if
```math
\tag{4}
\mu+\Delta\text{ is }K\text{-dominant},\qquad V_{\mu+\Delta}\subset V_\mu\otimes\mathfrak p,
```
then $`X`$ is non-unitary up to level $`\mathfrak p`$.

**Proof.** The image theorem and [Lemma 3.10](../../../paper/03.md#L122) identify the selected constituent. On multiplicity spaces the central twist cancels in $`B_\tau`$. By (D5) the kernel of $`C_\tau(v)B_\tau`$ equals $`\ker B_\tau`$. Thus $`[J(v):\tau]=\mathrm{rank}\, B_\tau`$, including at the walls by [Lemma 3.11](../../../paper/03.md#L132). The projected Gram matrices of enveloping translates have polynomial entries by [Lemma 3.6](../../../paper/03.md#L73). At each parameter choose a basis with nonsingular Gram matrix. Constancy of dimension makes this a basis nearby, so the inertia is locally constant and hence constant on the ray.

Choose $`Y`$ real and $`u\in U`$ with $`P_\tau M_z(Y)u\ne0`$, where $`M_z(Y)`$ is multiplication by the real parameter coefficient. For $`w(v)=P_\tau\pi_v(Y)u`$, invariance gives
```math
h_v(w(v),w(v))=-v^2\|P_\tau M_z(Y)u\|^2+O(v).
```
The leading coefficient is negative. Constancy gives the negative index at zero. Tensor both residual signs with the same nonisotropic vectors on the fixed factors and apply (1) and (4). $`\square`$

## Application in Lean

For the selected image, the change of order and the factorization on multiplicity spaces are explicit hypotheses. Centrality fixes the internal factor. Regularity and injectivity of the complementary factors give constant rank. Equation (4) is required for the ambient conclusion.

On the multiplicity space of $`\tau`$, write $`B_\tau`$ for the fixed internal factor and $`C_\tau(v)`$ for the complementary factor. The crucial equality is
```math
\ker\bigl(C_\tau(v)B_\tau\bigr)=\ker B_\tau,\qquad [J(v):\tau]_K=\mathrm{rank}\,B_\tau\quad(v\ge0).
```

**Lean.** [`theorem312`](../../../../../lean/AlgebraicFPP/Theorem312.lean#L67) · [`normalized_compact_deformation_and_transfer_of_levi_product`](../../../../../lean/ClassicalFPP/SectionThreeNormalizedDeformation.lean#L394) · [`standardIntertwiner_on_multiplicity_constant_of_central_integral`](../../../../../lean/ClassicalFPP/SectionThreeCentralFactor.lean#L47) · [`multiplicity_injective_of_local`](../../../../../lean/ClassicalFPP/SectionThreeLocalFactors.lean#L291) · [`spectator_slice`](../../../../../lean/ClassicalFPP/SectionThreeLeviProductTransfer.lean#L216)
