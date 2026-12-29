# Hecke algebras and locally unital modules

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. Choose the
[decomposition of the compact coordinate coalgebra](HeckeCoordinates.lean#L22)
into finite-dimensional simple coalgebras. Its finite sums of isotypic
projections are denoted by $e_F$, where $F$ runs through finite sets of summands.
Write $\mathcal H(H)$ for the [Hecke algebra of the pair](Hecke.lean#L26).
It combines convolution on the compact factor and the action of $U(\mathfrak g)$,
identifying the two infinitesimal actions of $\operatorname{Lie}(K)$.
A module is *locally unital* if for every $v$ there is an $F$ such that
$e_{F'}v=v$ for all finite $F'\supseteq F$.

**Proposition.** The Hecke action of every algebraic $H$-module is locally
unital. Every locally unital action on a complex vector space is recovered
from an algebraic $H$-module on that space. A linear map intertwines the
Hecke actions if and only if it intertwines both the group and Lie actions.

**Proof.** The coefficient map of a vector has finite support in the compact
coalgebra decomposition. This gives [`heckeAction_local`](Hecke.lean#L44). Conversely,
on a locally unital module, the compact matrix coefficients reconstruct a
coaction. To apply an enveloping operator to $v$, first choose a compact
projection fixing $v$. The multiplication identities for larger projections
make this action independent of the choice. The Hecke relations give the
[covariance and differential equations](HeckeRecovery.lean#L137).
The resulting joint module induces the original Hecke action by
[`heckeAction_ofHeckeAction`](Hecke.lean#L94). Commutation with convolution recovers
colinearity, and evaluation on vectors fixed by a local identity recovers
commutation with the Lie operators. Conversely these two identities imply
commutation with each pure tensor, hence with the whole algebra. This is
[`heckeHomEquiv`](Hecke.lean#L62). $\square$

## Lean sources

To import the first file, use `import SharedGK.HeckeAlgebras.PairRestrictionData`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [PairRestrictionData](PairRestrictionData.lean) | Compatibility of the enveloping algebra action with compact restriction | [`enveloping_adjoint`](PairRestrictionData.lean#L32) |
| [Hecke](Hecke.lean) | Local identities, recovery of the module and recognition of intertwiners | [`heckeHomEquiv`](Hecke.lean#L62) |
| [HeckeCoordinates](HeckeCoordinates.lean) | Decompositions of the compact coordinate coalgebras and restriction | [`restriction`](HeckeCoordinates.lean#L43) |
| [HeckeAction](HeckeAction.lean) | Action of a pure tensor in the Hecke algebra | [`action_tmul`](HeckeAction.lean#L164) |
| [HeckeEquations](HeckeEquations.lean) | Criterion for a Hecke intertwiner in terms of the two actions | [`action_intertwines_iff`](HeckeEquations.lean#L51) |
| [HeckeRecovery](HeckeRecovery.lean) | Recovery of the covariance and differential identities | [`recovered_equations`](HeckeRecovery.lean#L137) |
| [HeckeRightAction](HeckeRightAction.lean) | Commutation of the restricted right action with left multiplication | [`restrictionRightLinear_left`](HeckeRightAction.lean#L74) |

## Lemmas and theorems

<details>
<summary>All 21 public lemmas and theorems in this folder</summary>

- **PairRestrictionData** — [`enveloping_adjoint`](PairRestrictionData.lean#L32)
- **Hecke** — [`idempotent_left`](Hecke.lean#L33), [`heckeAction_local`](Hecke.lean#L44), [`hecke_intertwines`](Hecke.lean#L49), [`heckeAction_ofHeckeAction`](Hecke.lean#L94)
- **HeckeAction** — [`weakAction_tmul`](HeckeAction.lean#L132), [`exists_localUnit_pairAction`](HeckeAction.lean#L152), [`action_tmul`](HeckeAction.lean#L164), [`action_rightTensorQuotient`](HeckeAction.lean#L171), [`action_intertwines`](HeckeAction.lean#L226)
- **HeckeEquations** — [`pairAction_tmul_apply`](HeckeEquations.lean#L35), [`pairAction_compact_apply`](HeckeEquations.lean#L41), [`action_intertwines_iff`](HeckeEquations.lean#L51), [`recovered_action`](HeckeEquations.lean#L87)
- **HeckeRecovery** — [`quotient_mul_tmul`](HeckeRecovery.lean#L34), [`reconstructed_covariance`](HeckeRecovery.lean#L87), [`recoveredLieAction_apply`](HeckeRecovery.lean#L108), [`recovered_equations`](HeckeRecovery.lean#L137)
- **HeckeRightAction** — [`restrictionRightLinear_tmul`](HeckeRightAction.lean#L47), [`restrictionRightLinear_mul`](HeckeRightAction.lean#L52), [`restrictionRightLinear_left`](HeckeRightAction.lean#L74)

</details>
