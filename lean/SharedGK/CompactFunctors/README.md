# Bernstein and Zuckerman functors

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

**Definition.** Let $H=(\mathfrak g,K)$ and $J=(\mathfrak g,L)$ be algebraic
Harish–Chandra pairs. A [compatible homomorphism](CompactRestriction.lean#L18)
$r:L\to K$ is algebraic, satisfies $\iota_J=\iota_H\circ dr$ and intertwines
the two adjoint actions on $\mathfrak g$. Put $R=\operatorname{Res}_r$.
The [right adjoint to restriction](../LieInduction/RightAdjoint.lean#L86)
specialized to the identity on $\mathfrak g$ is the Zuckerman functor
$\Gamma$. Thus $R\dashv\Gamma$ by [`zuckermanAdjunction`](CompactRestriction.lean#L73).

Use the [locally unital Hecke modules](../HeckeAlgebras/) of the two pairs.

**Lemma (Bernstein adjunction).** Let $A$ and $B$ denote the Hecke algebras of $H$ and $J$. The homomorphism supplies a right $B$-action on $A$ commuting with left multiplication by $A$. The functor $Z\mapsto A\otimes_B Z$ is left adjoint to the functor assigning to $X$ the locally unital part of $\operatorname{Hom}_A(A,X)$.

**Proof.** On $\operatorname{Hom}_A(A,X)$ the action is $(b f)(a)=f(ab)$. The locally unital part consists of those vectors fixed by every sufficiently large finite sum of the mutually orthogonal compact isotypic projections for $L$. A morphism $F:A\otimes_B Z\to X$ gives $z\mapsto(a\mapsto F(a\otimes z))$. This map intertwines the $B$-action by the balancing relation. Its range is locally unital since $Z$ is locally unital. Conversely, evaluation of such an intertwiner gives a balanced map, and the two correspondences are inverse. The recovery of the two joint actions from locally unital Hecke actions identifies the Hecke intertwiners with the morphisms in the two categories by `GK.heckeHomEquiv`. This proves `CompactMap.bernsteinAdjunction`. $\square$

In the notation of the lemma, $\Pi(Z)=A\otimes_B Z$ and
$R^{\mathrm{comp}}(X)=\operatorname{Hom}_A(A,X)_{\mathrm{lu}}$.
The subscript denotes the locally unital part. The proved adjunction is
[$\Pi\dashv R^{\mathrm{comp}}$](BernsteinAdjunction.lean#L102).
The distinction between $R$ and $R^{\mathrm{comp}}$ determines which
adjunction is used in each derived construction.

## Lean sources

To import the first file, use `import SharedGK.CompactFunctors.CompactRestriction`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [CompactRestriction](CompactRestriction.lean) | Ordinary compact restriction and its right adjoint | [`zuckermanAdjunction`](CompactRestriction.lean#L73) |
| [Compact](Compact.lean) | Bernstein induction by the balanced tensor product | [`bernstein`](Compact.lean#L89) |
| [BernsteinAdjunction](BernsteinAdjunction.lean) | The adjunction of Bernstein induction and completed restriction | [`bernsteinAdjunction`](BernsteinAdjunction.lean#L102) |
| [RegularBernstein](RegularBernstein.lean) | Evaluation of the regular bimodule for the identity homomorphism | [`regularBernsteinIso`](RegularBernstein.lean#L122) |
| [BernsteinCoordinates](BernsteinCoordinates.lean) | Presentation of the balanced tensor product on the coordinate algebras | [`bernsteinPresentation`](BernsteinCoordinates.lean#L29) |
| [BernsteinEvaluation](BernsteinEvaluation.lean) | Compatibility of Bernstein induction with evaluation | [`bernsteinEvaluation`](BernsteinEvaluation.lean#L102) |
| [CoefficientRestriction](CoefficientRestriction.lean) | Evaluation of the counit of the compact adjunction | [`coefficientZuckerman_counit`](CoefficientRestriction.lean#L59) |

## Lemmas and theorems

<details>
<summary>All 12 public lemmas and theorems in this folder</summary>

- **CompactRestriction** — [`restrict_compactAction`](CompactRestriction.lean#L63), [`restrict_lieAction`](CompactRestriction.lean#L66)
- **Compact** — [`rightAction_mul`](Compact.lean#L34), [`rightAction_commute`](Compact.lean#L40), [`bernstein_localUnit`](Compact.lean#L63), [`bernstein_heckeAction`](Compact.lean#L72), [`bernstein_map_tmul`](Compact.lean#L95)
- **BernsteinAdjunction** — [`completed_local`](BernsteinAdjunction.lean#L38), [`bernsteinHom_apply`](BernsteinAdjunction.lean#L84)
- **RegularBernstein** — [`regular_right`](RegularBernstein.lean#L51), [`rightAction_regular`](RegularBernstein.lean#L76)
- **CoefficientRestriction** — [`coefficientZuckerman_counit`](CoefficientRestriction.lean#L59)

</details>
