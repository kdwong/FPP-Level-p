# Parabolic pairs and their Levi factors

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

## Hypotheses for the proper parabolic

Fix the [Cartan data](../../ClassicalFPP/CompactBottomCartan.lean) of the
[proper parabolic case of Theorem 2.3](../../verification/README.md#the-proper-parabolic).
In particular, the real Lie algebra is finite dimensional and semisimple,
its complexification $\mathfrak g$ has nondegenerate Killing form, and the
Cartan involution gives $\mathfrak g=\mathfrak k\oplus\mathfrak p$.
Let $\mathfrak q=\mathfrak l+\mathfrak u$ be a proper $\theta$-stable parabolic
with opposite $\overline{\mathfrak q}$, common Levi algebra $\mathfrak l$,
Levi group $L$ and compact Levi group $J=K\cap L$. Write
$\mathfrak j=\mathrm{Lie}\,J$ and $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$.
Use the specified compact Cartan, compatible positive systems and real
adjoint action. The compact factors are linearly reductive, their complex
points separate regular functions, and the connectedness hypotheses are
those of the Cartan data. In the realization on all complex points, assume
that the ambient complex coordinate algebra is of finite type.
For the compact calculations fix the decompositions of the two coordinate
coalgebras into finite-dimensional subcoalgebras with the trivial summands distinguished.

**Proposition.** The ambient, restricted ambient, Levi and two parabolic
pairs are defined on the groups of complex points. The map $J\to K$ is
injective. The projections to $\mathfrak l$ are opposed, and the kernel
of $\mathfrak q\to\mathfrak l$ is $\mathfrak u$.

**Proof.** Restriction of regular functions to the compact Levi group is
surjective. Its quotient is of finite type. Precomposition is therefore
[injective on points](CompactLevi.lean#L41), where injectivity
uses only surjectivity of restriction. Evaluation of the adjoint coactions
and their differentials gives the [corresponding pairs](InductionPairs.lean#L50).
Both projections are equivariant, since their coefficient maps intertwine
the adjoint coactions. Write $\overline{\mathfrak u}$ for the opposite
nilradical. The decomposition $\mathfrak g=\mathfrak q\oplus\overline{\mathfrak u}$
and the equality $\overline{\mathfrak q}=\mathfrak l\oplus\overline{\mathfrak u}$
give [the intersection and sum identities](LeviProjections.lean#L49).
The [kernel assertion](LeviProjections.lean#L62) is the defining
property of the projection along $\mathfrak u$. $\square$

A specified presentation of the ambient group also gives a
[presentation of the compact Levi](../RationalRepresentations/SmallPresentation.lean#L93)
on the quotient coordinate algebra. The construction of the parabolic
functors uses the same category of algebraic modules in either presentation.

## Induction in stages

**Proposition.** Let $a$ be dominant for the full positive system, and
suppose that $\mathfrak q$ contains the parabolic $\mathfrak q_a$ determined
by $a$. Put $\mathfrak r=\mathfrak q_a\cap\mathfrak l$. For a parabolic
$\mathfrak b$ in this chain let $S_{\mathfrak b}$ be the dimension of the
compact part of its nilradical in the corresponding ambient Lie algebra.
For a Harish–Chandra coefficient $Z$ of the Levi of $\mathfrak q_a$ with
a specified infinitesimal character there is an isomorphism
```math
\mathcal R^{S_{\mathfrak q_a}}_{\mathfrak q_a}(Z)\simeq
\mathcal R^{S_{\mathfrak q}}_{\mathfrak q}
  \left(\mathcal R^{S_{\mathfrak r}}_{\mathfrak r}(Z)\right).
```

**Proof.** The compact stabilizer of $a$ supplies the intermediate compact
factor. With normalized left integrals, the
[relative vanishing theorem](../../ClassicalFPP/NestedRelativeRightVanishing.lean#L107)
gives vanishing above $S_{\mathfrak r}$. Apply the
[comparison for nested induction](../../ClassicalFPP/NestedRelativeInductionFiniteMultiplicity.lean#L1208)
to the coefficient $Z$ and this vanishing. This gives
[`projectedRightInductionStagesIsoObj`](../../ClassicalFPP/NestedRelativeRightVanishing.lean#L233). $\square$

The assertion concerns this nested parabolic and the indicated degrees.
The [outer induction hypothesis](../../AlgebraicFPP/InductionInStages.lean#L69)
used in applications is stated separately.

## Lean sources

To import the first file, use `import SharedGK.ParabolicPairs.InductionPairs`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [InductionPairs](InductionPairs.lean) | Construction of the ambient, restricted, Levi and two parabolic pairs | [`levi`](InductionPairs.lean#L161) |
| [LeviExtension](LeviExtension.lean) | Recovery of a Levi presentation after extension and restriction | [`restrict_extendLevi`](LeviExtension.lean#L53) |
| [LeviProjections](LeviProjections.lean) | Opposed projections and identification of the positive kernel | [`positiveProjection_kernel`](LeviProjections.lean#L62) |
| [CompactLevi](CompactLevi.lean) | The compact Levi homomorphism and its injectivity | [`compactMap_injective`](CompactLevi.lean#L41) |
| [CompactPairs](CompactPairs.lean) | The compact Lie algebra with the two compact group actions | [`compactAtLeviPresentation`](CompactPairs.lean#L51) |
| [RightInduction](RightInduction.lean) | The normalized right functor for a proper parabolic | [`rightInduction`](RightInduction.lean#L23) |
| [Induction](Induction.lean) | The normalized left functor for a proper parabolic | [`leftInduction`](Induction.lean#L23) |

## Lemmas and theorems

<details>
<summary>All 10 public lemmas and theorems in this folder</summary>

- **InductionPairs** — [`conjugate`](InductionPairs.lean#L38), [`restricted_injective`](InductionPairs.lean#L90), [`finiteType_levi`](InductionPairs.lean#L119), [`leviStable`](InductionPairs.lean#L143), [`parabolicStable`](InductionPairs.lean#L146), [`oppositeStable`](InductionPairs.lean#L149)
- **LeviExtension** — [`restrict_extendLevi`](LeviExtension.lean#L53)
- **LeviProjections** — [`opposed`](LeviProjections.lean#L49), [`positiveProjection_kernel`](LeviProjections.lean#L62)
- **CompactLevi** — [`compactMap_injective`](CompactLevi.lean#L41)

</details>
