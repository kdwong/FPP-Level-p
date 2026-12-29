# Parabolic inflation and normalization

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

**Definition.** Let $J$ act on $\mathfrak g$ as the compact factor of a
Harish–Chandra pair. Suppose that $\mathfrak l\subseteq\mathfrak q$ are
[stable subalgebras](../LieInduction/Stable.lean#L15) and that
$p:\mathfrak q\to\mathfrak l$ is a [$J$-equivariant Lie retraction](Projection.lean#L22).
Put $\mathfrak u=\ker p$. An opposed projection $\bar p$ retracts a second
stable subalgebra $\overline{\mathfrak q}$ onto $\mathfrak l$, with
$\mathfrak q\cap\overline{\mathfrak q}=\mathfrak l$ and
$\mathfrak q+\overline{\mathfrak q}=\mathfrak g$.

**Proposition.** Write $Z^\#=Z\otimes\det(\mathfrak u)$ for a Levi module
$Z$ tensored with the top exterior power of $\mathfrak u$. On either
inflation of $Z^\#$, the compact action is multiplied by the determinant of
the action on $\mathfrak u$. For $X$ in the chosen subalgebra with image
$Y$ in $\mathfrak l$, the Lie action is
$$
\sigma_Z(Y)+\operatorname{tr}\bigl(\operatorname{ad}(Y)|_{\mathfrak u}\bigr)\operatorname{id}_Z .
$$
In particular, the kernel of the chosen projection acts trivially.

**Proof.** The [differential of the determinant](../CharacterTwists/Determinant.lean#L32)
is the trace. Apply the [twist formula](../CharacterTwists/) before inflation
by the projection. This gives the actions for
[the original subalgebra](Opposed.lean#L35) and for
[the opposed subalgebra](Opposed.lean#L63). Both
inflations use the determinant of $\ker p$. If $Y=0$ both terms vanish. $\square$

## The ordinary comparison for a parabolic

Assume the [proper parabolic hypotheses](../ParabolicPairs/). Write
$D(Z)=\operatorname{Coind}^{\mathfrak g}_{\mathfrak q}(Z^\#)_{\mathrm{rat}}$,
where the rational part is taken for $J$.

**Lemma.** There is a unique $(\mathfrak g,J)$-morphism
$$
j_Z\colon U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z^\#
\longrightarrow D(Z)
$$
whose composite with evaluation at $1$ takes $1\otimes z$ to $z$ for every $z\in Z^\#$.

**Proof.** The Poincaré–Birkhoff–Witt decomposition for the two opposed parabolics yields a $\mathfrak q$-equivariant map from the tensor product to $Z^\#$ with the specified values. The corresponding projection is equivariant under $J$ because $J$ stabilizes the two parabolics and their common Levi subalgebra. By the adjunction for rational coinduction this map determines $j_Z$. The equality $\mathfrak g=\mathfrak q+\overline{\mathfrak q}$ implies that the vectors $1\otimes z$ generate the tensor product over $U(\mathfrak q)$. Hence the evaluation map, and therefore $j_Z$, is unique. $\square$

The construction uses [`exists_parabolic_evaluation`](PBWEvaluation.lean#L23) and
[`exists_coinduction_morphism`](../LieInduction/InducedComparison.lean#L42). The prescribed value
is [`oppositeComparison_generator`](OppositeComparison.lean#L62). The comparison
of ordinary functors is used before passage to the [bottom layer](../BottomLayer/).

## Infinitesimal character

**Proposition.** In the proper parabolic setting, suppose that $Z$ has Levi
infinitesimal character with parameter $\lambda$. Write $\rho(\mathfrak u)$
for the half-sum of the roots of the nilradical. Both ordinary normalized
modules above have infinitesimal character $\chi_{\lambda+\rho(\mathfrak u)}$.
If the complex points of the ambient compact group separate regular functions
and its coordinate ring has no nontrivial idempotents, the same is true of
every subquotient of $\mathcal R^n_{\mathfrak q}(Z)$ for every $n\geq 0$.

**Proof.** The central projections for the two parabolics, with the determinant
twist, give the character on [the opposite-induced module](../../ClassicalFPP/OppositeInducedInfinitesimalCharacter.lean#L140)
and on [rational coinduction](../../ClassicalFPP/RationalCoinducedInfinitesimalCharacter.lean#L73).
Connectedness implies that the group
[fixes the enveloping algebra centre](../../ClassicalFPP/RightCohomologicalSubquotientCharacter.lean#L60).
Consequently the scalar action of every central element
[passes to the derived Zuckerman functor](../../ClassicalFPP/SectionFourZuckermanCentralAction.lean#L213).
It passes to subobjects and quotients by equivariance of the structure maps.
This proves [`rightCohomologicalSubquotient_hasInfinitesimalCharacter`](../../ClassicalFPP/RightCohomologicalSubquotientCharacter.lean#L110). $\square$

## Lean sources

To import the first file, use `import SharedGK.Normalization.Projection`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [Projection](Projection.lean) | Inflation along an equivariant retraction and the action on its kernel | [`inflate_lieAction`](Projection.lean#L57) |
| [Opposed](Opposed.lean) | The same determinant twist for the two opposed subalgebras | [`oppositeInflation_lieAction`](Opposed.lean#L63) |
| [Normalization](Normalization.lean) | The morphism between the normalized ordinary functors | [`normalizedParabolicMap`](Normalization.lean#L86) |
| [OppositeComparison](OppositeComparison.lean) | Evaluation of the comparison on each inducing vector | [`oppositeComparison_generator`](OppositeComparison.lean#L62) |
| [PBWEvaluation](PBWEvaluation.lean) | The relative Poincaré–Birkhoff–Witt projection | [`exists_parabolic_evaluation`](PBWEvaluation.lean#L23) |
| [RadicalDeterminant](RadicalDeterminant.lean) | Agreement of the two determinant characters and of their differentials | [`positiveDeterminant_differential`](RadicalDeterminant.lean#L48) |

## Lemmas and theorems

<details>
<summary>All 22 public lemmas and theorems in this folder</summary>

- **Projection** — [`π_embedding`](Projection.lean#L35), [`inflate_lieAction`](Projection.lean#L57), [`inflate_compactAction`](Projection.lean#L60), [`radicalInclusion_mem`](Projection.lean#L82), [`radicalInclusion_injective`](Projection.lean#L87), [`radicalInclusion_lie`](Projection.lean#L94), [`radicalInclusion_compact`](Projection.lean#L97), [`radical_evaluation`](Projection.lean#L100), [`twist_lieAction`](Projection.lean#L112), [`twist_compactAction`](Projection.lean#L120)
- **Opposed** — [`normalizedInflation_compactAction`](Opposed.lean#L30), [`normalizedInflation_lieAction`](Opposed.lean#L35), [`normalizedInflation_radical`](Opposed.lean#L42), [`oppositeInflation_lieAction`](Opposed.lean#L63)
- **Normalization** — [`normalizedInductionFunctor_obj`](Normalization.lean#L82)
- **OppositeComparison** — [`exists_oppositeComparison`](OppositeComparison.lean#L52), [`oppositeComparison_generator`](OppositeComparison.lean#L62)
- **PBWEvaluation** — [`exists_parabolic_evaluation`](PBWEvaluation.lean#L23)
- **RadicalDeterminant** — [`radicalEquiv_lie`](RadicalDeterminant.lean#L33), [`radicalEquiv_compact`](RadicalDeterminant.lean#L40), [`positiveDeterminant_differential`](RadicalDeterminant.lean#L48), [`positiveDeterminant_value`](RadicalDeterminant.lean#L62)

</details>
