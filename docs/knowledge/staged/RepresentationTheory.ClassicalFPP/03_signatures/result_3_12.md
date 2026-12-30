---
id: classical_fpp.result_3_12
title: Theorem 3.12 — Deformation and transfer to the first level
kind: theorem
status: staged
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
  - ClassicalFPP.SectionThreeCentralFactor
  - ClassicalFPP.SectionThreeLocalFactors
  - ClassicalFPP.SectionThreeLeviProductTransfer
  - ClassicalFPP.SectionThreeNormalizedDeformation
  declarations:
  - ClassicalFPP.SectionThree.standardIntertwiner_on_multiplicity_constant_of_central_integral
  - ClassicalFPP.SectionThree.StandardIntertwinerFactorization.multiplicity_injective_of_local
  - ClassicalFPP.SectionThree.LeviProductPresentation.spectator_slice
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_transfer_of_levi_product
---

# 3.12 — Deformation and transfer to the first level

**Statement.** Write $Z=Z_{\mathrm{res}}\boxtimes Z_u$ as in [Theorem 2.3](../../../paper/02.md#L35), with fixed unitary-group factors $Z_u$. On the residual factor take $S(v)=I_P(\sigma,\nu_0+vz)$ in a common compact picture for $v\geq0$, with $\nu_0,z$ real. Assume the following conditions of pp. 18–19.

1. **(D1)** The lowest residual type $U$ occurs once in $S(v)$. Its irreducible constituent $J(v)$ satisfies $J(0)=Z_{\mathrm{res}}$.
2. **(D2)** On the selected tempered summand the standard operator is nonzero on $U$ and factors, up to the changes in [Lemma 3.11](../../../paper/03.md#L132), as $C(v)B(v)$. The internal operator $B(v)$ is on a Levi with fixed remaining data and central twist $vz$. The multiplicity spaces and internal summands are fixed, including at equal parameters.
3. **(D3)** Every $J(v)$ is Hermitian.
4. **(D4)** For some $\tau\subset U\otimes\mathfrak p_{\mathrm{res}}$, the map $\Phi_z(Y\otimes w)=z(Y_{\mathfrak a})\phi(w)$ satisfies $\Phi_zP_\tau\ne0$.
5. **(D5)** Each rank-one factor of $C(v)$ is regular and injective on every compact type contributing to $\tau$ at that step.

Normalize positively on $U$. Then $q_{J(0)}(\tau)>0$. Extend $\Delta=\operatorname{hw}(\tau)-\operatorname{hw}(U)$ by zero on the other Levi factors. For the corresponding lowest type $\mu$ of $X$, if
$$
\tag{4}
\mu+\Delta\text{ is }K\text{-dominant},\qquad V_{\mu+\Delta}\subset V_\mu\otimes\mathfrak p,
$$
then $X$ is non-unitary up to level $\mathfrak p$.

**Proof.** The image theorem and [Lemma 3.10](../../../paper/03.md#L122) identify the selected constituent. On multiplicity spaces the central twist cancels in $B_\tau$. By (D5) the kernel of $C_\tau(v)B_\tau$ equals $\ker B_\tau$. Thus $[J(v):\tau]=\operatorname{rank} B_\tau$, including at the walls by [Lemma 3.11](../../../paper/03.md#L132). The projected Gram matrices of enveloping translates have polynomial entries by [Lemma 3.6](../../../paper/03.md#L73). At each parameter choose a basis with nonsingular Gram matrix. Constancy of dimension makes this a basis nearby, so the inertia is locally constant and hence constant on the ray.

Choose $Y$ real and $u\in U$ with $P_\tau M_z(Y)u\ne0$, where $M_z(Y)$ is multiplication by the real parameter coefficient. For $w(v)=P_\tau\pi_v(Y)u$, invariance gives
$$
h_v(w(v),w(v))=-v^2\|P_\tau M_z(Y)u\|^2+O(v).
$$
The leading coefficient is negative. Constancy gives the negative index at zero. Tensor both residual signs with the same nonisotropic vectors on the fixed factors and apply (1) and (4). $\square$

## Lean verification

The formal deduction uses the specified standard image and factorization results. Local regularity, injectivity and the ambient occurrence in (4) must be supplied in each family.

[`standardIntertwiner_on_multiplicity_constant_of_central_integral`](../../../../../lean/ClassicalFPP/SectionThreeCentralFactor.lean#L47) · [`multiplicity_injective_of_local`](../../../../../lean/ClassicalFPP/SectionThreeLocalFactors.lean#L291) · [`spectator_slice`](../../../../../lean/ClassicalFPP/SectionThreeLeviProductTransfer.lean#L216) · [`normalized_compact_deformation_and_transfer_of_levi_product`](../../../../../lean/ClassicalFPP/SectionThreeNormalizedDeformation.lean#L394)
