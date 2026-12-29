# Comparison of the normalized functors

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Assume the [proper parabolic hypotheses](../ParabolicPairs/).
Write $J=K\cap L$, $\mathfrak j=\operatorname{Lie}(J)$,
$S=\dim(\mathfrak u\cap\mathfrak k)$ and $W=\mathfrak k/\mathfrak j$.
Write $\Pi$ and $\Gamma$ for the
[two compact functors](../CompactFunctors/) from $(\mathfrak g,J)$ to $(\mathfrak g,K)$.

## Changes of presentation

**Proposition.** In every degree the two normalized functors on algebraic
pairs agree, up to natural isomorphism, with their formulas on the chosen
coordinate algebras. The comparison for the right functor identifies the
evaluation maps after restriction to the compact Lie algebra.

**Proof.** Evaluate the compact coactions on the groups of complex points.
The [determinant](CanonicalTwist.lean#L51) and
[inflation](CanonicalTwist.lean#L57) comparisons identify the
normalized coefficients. Uniqueness of adjoints then gives the Lie
[induction](CanonicalLie.lean#L76) and
[coinduction](CanonicalLie.lean#L65) isomorphisms.
The latter preserves the [normalized counit](CanonicalCounit.lean#L46).
Apply the compact comparisons to projective and injective resolutions,
respectively, to obtain [`leftInductionIdentity`](CanonicalLeft.lean#L67) and
[`rightInductionIdentity`](CanonicalRight.lean#L25). The
[ordinary evaluation square](CompactEvaluation.lean#L71)
passes to cohomology by [`projectionIso_square`](../DerivedFunctors/DerivedSquare.lean#L36). This is
[`compactEvaluation_derived_square`](DerivedEvaluation.lean#L84). $\square$

## The middle-degree comparison

**Theorem.** For every isomorphism
$\epsilon:(\bigwedge^{\dim W}W)^*\xrightarrow{\sim}\mathbb C$ there is
a natural isomorphism $L_S\Pi\simeq R^S\Gamma$. On restriction to
$\mathfrak k$ it is the compact comparison associated to $\epsilon$.

**Proof.** The compact comparison identifies the multiplicity of each
finite-dimensional compact type $T$ on the two sides. Compare the action maps
on $T$ and on $T\otimes\mathfrak g$, where $\mathfrak g$ has the adjoint action.
The [identity for the adjoint action](../../ClassicalFPP/BernsteinZuckermanAmbientComparison.lean#L238)
shows that the compact isomorphism intertwines the Lie action on the image
of every compact intertwiner from $T$. Such images span the module by
local finiteness. The compact maps are thus ambient morphisms. Their
inverses also intertwine the actions and naturality holds on the underlying
spaces. This proves [`exists_bernsteinZuckermanMiddle_ambientNatIso`](../../ClassicalFPP/BernsteinZuckermanAmbientComparison.lean#L281)
and hence [`hasAmbientComparison`](AmbientMiddle.lean#L33). $\square$

**Remark.** The theorem applies to one and the same $(\mathfrak g,J)$-module.
For cohomological induction, write $I(Z)$ and $D(Z)$ for the normalized
ordinary induced and coinduced modules of [the ordinary comparison](../Normalization/).
The map from left to right induction is the composite
$$
L_S\Pi I(Z)\ \xrightarrow{\sim}\ R^S\Gamma I(Z)
  \xrightarrow{\,R^S\Gamma(j_Z)\,}\ R^S\Gamma D(Z).
$$
Its behavior on a prescribed compact type is the
[bottom-layer comparison](../BottomLayer/). In general the second arrow
requires a separate argument.

## The weakly good range

**Proposition.** Suppose $Z$ is a simple Levi module with infinitesimal
parameter $\lambda$ in the [weakly good range](../../CohomologicalInduction.md#parabolic-induction).
The normalized ordinary opposite-induced module $I(Z)$ is irreducible.
If $Z$ is also admissible with a nondegenerate invariant Hermitian form,
then $j_Z$ is an isomorphism and $\mathcal R^S_{\mathfrak q}(Z)$ is
isomorphic to its restricted Hermitian dual.

**Proof.** Twisting by the determinant preserves simplicity and shifts
the Levi parameter by $2\rho(\mathfrak u)$. The
[ordinary irreducibility criterion](../../ClassicalFPP/OppositePairIrreducibility.lean#L102)
therefore gives [`normalizedOppositeInduced_isIrreducible`](../../ClassicalFPP/NormalizedOppositeIrreducibility.lean#L46).
Under the additional hypotheses the
[finite-multiplicity comparison](../../ClassicalFPP/GoodRangeCohomologicalHermitian.lean#L62)
identifies $I(Z)$ with $D(Z)$. Apply the preceding theorem and
[Hermitian duality](../HermitianForms/) to the self-duality of $Z$. This gives
[`exists_rightCohomologicalInductionHermitianSelfDual`](../../ClassicalFPP/GoodRangeCohomologicalHermitian.lean#L127). $\square$

For an irreducible middle-degree output the
[form theorem](../../ClassicalFPP/GoodRangeCohomologicalHermitian.lean#L161)
gives a nondegenerate invariant Hermitian form. Irreducibility of this
derived output is an additional hypothesis of that theorem.

## Lean sources

To import the first file, use `import SharedGK.Comparison.CanonicalTwist`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [CanonicalTwist](CanonicalTwist.lean) | Comparison of determinant twists and the two inflations | [`determinantIdentity`](CanonicalTwist.lean#L51) |
| [CanonicalLie](CanonicalLie.lean) | Comparison of restriction and its two Lie adjoints | [`normalizedInductionIdentity`](CanonicalLie.lean#L76) |
| [CanonicalCounit](CanonicalCounit.lean) | The coinduction counit after normalization | [`normalizedCoinductionIdentity_evaluation`](CanonicalCounit.lean#L46) |
| [CanonicalZuckerman](CanonicalZuckerman.lean) | Comparison of the compact right adjoints in all degrees | [`zuckermanIdentity`](CanonicalZuckerman.lean#L54) |
| [CanonicalLeft](CanonicalLeft.lean) | Identification of the left functor with its coefficient formula | [`leftInductionIdentity`](CanonicalLeft.lean#L67) |
| [CanonicalRight](CanonicalRight.lean) | Identification of the right functor and its joint subquotients | [`rightInductionIdentity`](CanonicalRight.lean#L25) |
| [ComparisonEvaluation](ComparisonEvaluation.lean) | Evaluation of the normalized parabolic comparison | [`comparison_evaluation`](ComparisonEvaluation.lean#L69) |
| [CompactEvaluation](CompactEvaluation.lean) | The square for evaluation and compact restriction | [`compactEvaluation_square`](CompactEvaluation.lean#L71) |
| [CompactNaturality](CompactNaturality.lean) | Naturality in the ambient and compact coefficients | [`compactNaturality`](CompactNaturality.lean#L75) |
| [DerivedEvaluation](DerivedEvaluation.lean) | The induced square in every cohomological degree | [`compactEvaluation_derived_square`](DerivedEvaluation.lean#L84) |
| [MiddleComparison](MiddleComparison.lean) | The prescribed compact restriction of the middle-degree isomorphism | [`HasAmbientComparison`](MiddleComparison.lean#L36) |
| [AmbientMiddle](AmbientMiddle.lean) | Existence of the ambient comparison with that restriction | [`hasAmbientComparison`](AmbientMiddle.lean#L33) |

## Lemmas and theorems

<details>
<summary>All 9 public lemmas and theorems in this folder</summary>

- **CanonicalCounit** — [`coinductionIdentity_evaluation`](CanonicalCounit.lean#L27), [`normalizedCoinductionIdentity_evaluation`](CanonicalCounit.lean#L46)
- **CanonicalRight** — [`induced_joint_subquotient_iff`](CanonicalRight.lean#L43)
- **ComparisonEvaluation** — [`oppositeEvaluation_generator`](ComparisonEvaluation.lean#L62), [`comparison_evaluation`](ComparisonEvaluation.lean#L69)
- **CompactEvaluation** — [`compactEvaluation_square`](CompactEvaluation.lean#L71)
- **CompactNaturality** — [`compactNaturality`](CompactNaturality.lean#L75)
- **DerivedEvaluation** — [`compactEvaluation_derived_square`](DerivedEvaluation.lean#L84)
- **AmbientMiddle** — [`hasAmbientComparison`](AmbientMiddle.lean#L33)

</details>
