---
id: classical_fpp.result_2_3
title: Theorem 2.3 — Lowest-type correspondence and bottom-layer signatures
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
- classical_fpp.external_bottom_layer_statement
- classical_fpp.bottom
- classical_fpp.cohom
- classical_fpp.kv_selection
- classical_fpp.kv_multiplicity
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - AlgebraicFPP
  - SharedGK.MultiplicitySpaces.MultiplicitySpaces
  declarations:
  - ClassicalFPP.theorem23_left_multiplicities
  - ClassicalFPP.theorem23_multiplicity_signature
  - ClassicalFPP.theorem23_identity_multiplicities
  - ClassicalFPP.theorem23_algebraic
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# 2.3 — Lowest-type correspondence and bottom-layer signatures

**Statement.** Let $X$ be irreducible and $\mu\in\mathcal L(X)$. Extend the compact Cartan to a fundamental Cartan and choose positive roots making $\mu+2\rho_c$ dominant. Write $\rho$ for their half-sum and $C^+$ for the closed dominant chamber. Put
```math
a=\lambda_a(\mu)=\mathrm{pr}_{C^+}(\mu+2\rho_c-\rho).
```
Let $\mathfrak q_a$ be the parabolic defined by $a$. Let $\mathfrak q=\mathfrak l+\mathfrak u\supseteq\mathfrak q_a$ be $\theta$-stable, with Levi subgroup $L$, and put $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. Write $2\rho(\mathfrak u\cap\mathfrak p)$ for the sum of the weights of $\mathfrak u\cap\mathfrak p$.

For the irreducible Levi module $Z$ corresponding to $X$ by the lowest-type correspondence and induction in stages, $X$ is the lowest-type subquotient of the left derived induction $\mathcal L_{\mathfrak q,S}(Z)$ and
```math
\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)\in\mathcal L(Z).
```
The correspondence preserves Hermiticity. Normalize the forms compatibly on the lowest types. For every occurring $(L\cap K)$-type $\xi+\Delta$ for which $\mu+\Delta$ is $K$-dominant, the bottom layer gives
```math
\tag{1}
p_X(\mu+\Delta)\geq p_Z(\xi+\Delta),\qquad
q_X(\mu+\Delta)\geq q_Z(\xi+\Delta).
```
The lowest inducing types correspond to lowest types of $X$.

**Proof.** Apply the lowest-type correspondence at $\mathfrak q_a$ and induction in stages to the intermediate Levi. The determinant twist on the noncompact summand gives precisely the displayed weight shift. The compact comparison identifies the bottom-layer images in the left and right constructions. The selected irreducible subquotient retains the lowest type. The invariant pairing descends to this subquotient, and compatible normalization identifies its restriction on the bottom layer with the inducing pairing.

On a positive or negative definite subspace of the inducing multiplicity space, a map preserving the form has trivial kernel. Its image has the same dimension and sign. Applying this to maximal definite subspaces of both signs gives (1) for the same inducing form. For $\mathfrak q=\mathfrak g$ the degree is zero and induction is the identity, giving equality. See p. 4 for the references to Salamanca-Riba–Vogan, Knapp–Vogan and Wong. $\square$

## Lean verification

The proof constructs the simple Levi module, proves uniqueness up to isomorphism, identifies the selected simple subquotient of left derived induction and treats Hermiticity. Equation (1) uses actual compact intertwiner spaces. A single choice of inducing form works for all dominant shifts. The full parabolic is treated separately. The algebraic hypotheses and the independent verification are recorded in the proof of [Theorem 2.3](../../../paper/02.md#L35).

[`theorem23_left_multiplicities`](../../../../../lean/AlgebraicFPP.lean#L198) · [`theorem23_multiplicity_signature`](../../../../../lean/AlgebraicFPP.lean#L214) · [`theorem23_identity_multiplicities`](../../../../../lean/SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L161) · [`theorem23_algebraic`](../../../../../lean/AlgebraicFPP.lean#L34)

[Hypotheses and verification](../../../../../lean/verification/README.md)
