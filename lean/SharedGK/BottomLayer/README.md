# The bottom layer and its image in a subquotient

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Use the [proper parabolic hypotheses](../ParabolicPairs/). Let $J=K\cap L$,
$\mathfrak k=\operatorname{Lie}(K)$, $\mathfrak r=\mathfrak k\cap\overline{\mathfrak q}$
and $s=\dim(\mathfrak u\cap\mathfrak k)$. Write $Z^\#=Z\otimes\det(\mathfrak u)$ and
$j_Z:I(Z)\to D(Z)$ for the
[ordinary comparison](../Normalization/) of normalized induction and coinduction.

Let $f_Z$ be the composite
$$
U(\mathfrak k)\otimes_{U(\mathfrak r)} Z^\#
\longrightarrow
\operatorname{Res}_{\mathfrak k}\bigl(U(\mathfrak g)
  \otimes_{U(\overline{\mathfrak q})} Z^\#\bigr)
\xrightarrow{\operatorname{Res}_{\mathfrak k}j_Z}
\operatorname{Res}_{\mathfrak k}D(Z).
$$
The first arrow is induced by the inclusion of the enveloping algebras. For $\mathfrak a=\mathfrak g,\mathfrak k$, let $\Gamma_{\mathfrak a}$ be the right adjoint to restriction from $K$ to $J$ with Lie algebra $\mathfrak a$.

**Proposition.** In every degree $n\geq 0$ there is a natural isomorphism
$$
\beta_n\colon
\operatorname{Res}_{\mathfrak k} R^n\Gamma_{\mathfrak g}
\xrightarrow{\;\sim\;}
R^n\Gamma_{\mathfrak k}\operatorname{Res}_{\mathfrak k}.
$$
For $s=\dim(\mathfrak u\cap\mathfrak k)$ the bottom-layer morphism is
$$
b_Z=\beta_s(D(Z))^{-1}\circ R^s\Gamma_{\mathfrak k}(f_Z).
$$
If $Z$ is presented by its matrix coefficients, the two descriptions give the same subspace of the induced object.

**Proof.** Lie induction from $\mathfrak k$ commutes with compact restriction on the generating vectors and hence on the balanced tensor product. Taking right adjoints gives $\beta_0$. The Poincaré–Birkhoff–Witt theorem gives exactness of Lie induction, so its right adjoint, Lie restriction, preserves injectives. Restricting an injective resolution therefore gives $\beta_n$. Evaluation of the coefficient maps preserves the adjunction counits. By the ordinary comparison lemma the resulting map agrees with $j_Z$, and the map of compact inductions agrees on the generators. Applying the two comparisons of injective resolutions gives the equality of the two bottom-layer maps after the canonical isomorphism of their sources. Precomposition with this isomorphism preserves the range. $\square$

The relevant declarations are `ClassicalFPP.ABPTV.bottomLayerOnGK`, `ClassicalFPP.ABPTV.compactEvaluation_derived_square`, `ClassicalFPP.ABPTV.bottomLayer_evaluation` and `ClassicalFPP.ABPTV.bottomLayerOnGK_range`.

## The subquotient image

**Lemma.** Let $a:M_1\to M_2$ be an ambient morphism. Let
$i:N\hookrightarrow M_2$ and $p:N\twoheadrightarrow X$ exhibit a simple
subquotient. Suppose that a projective compact object $T$ occurs in $X$
and that postcomposition by $a$ is surjective on the compact Hom spaces
from $T$. There are a monomorphism $k:N'\to M_1$ and an epimorphism
$q:N'\to X$ such that for every linear subspace $V\subseteq M_1$,
$$
q\bigl(k^{-1}(V)\bigr)=p\bigl(i^{-1}(a(V))\bigr).
$$

**Proof.** Form the pullback
$N'=\{(m,n)\in M_1\oplus N:a(m)=i(n)\}$.
Let $k(m,n)=m$ and $q(m,n)=p(n)$. Injectivity of $i$ gives injectivity
of $k$. Lift a nonzero compact morphism $T\to X$ through $p$ to
$v:T\to N$ by projectivity. Surjectivity on compact Hom spaces gives
$w:T\to M_1$ with $aw=iv$. Thus $(w,v)$ has image in $N'$, and its
composite with $q$ is nonzero. Since $X$ is simple, $q$ is epic.
The displayed identity follows by writing out the defining equality
$a(m)=i(n)$ for $m\in V$. This proves [`prescribed_pullback`](PrescribedPullback.lean#L30). $\square$

**Corollary.** In the [lowest-type correspondence](../LowestTypes/), a
selected realization by right induction gives a realization by left
induction with the same image of the bottom layer in $X$.

**Proof.** Take $a$ to be the [middle-degree comparison](../Comparison/)
of the two inductions and $T$ the prescribed compact type. The hypotheses
on the lowest Levi type, its parameter and the shifted ambient highest
weight give [`comparesBottomLayers`](LeftCorrespondence.lean#L36). In particular,
$a$ induces a bijection on the compact Hom space from $T$ and maps the
range of the left compact morphism onto the range of the right one.
Apply the lemma with $V$ equal to the former range. This gives
[`exists_left_image`](LeftCorrespondence.lean#L45). In the reverse passage through the
image of $a$, [`ComparesBottomLayers.select`](LeftSelection.lean#L84) gives inclusion
of the prescribed subspaces. $\square$

## Lean sources

To import the first file, use `import SharedGK.BottomLayer.CompactSource`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [CompactSource](CompactSource.lean) | The compact inducing vectors and comparison on their images | [`compactComparison_evaluation`](CompactSource.lean#L146) |
| [DirectBottomLayer](DirectBottomLayer.lean) | The right bottom-layer morphism in the common category | [`bottomLayerOnGK`](DirectBottomLayer.lean#L61) |
| [BottomLayerSquare](BottomLayerSquare.lean) | Transport of a morphism by compatible comparison isomorphisms | [`bottomLayerSquare`](BottomLayerSquare.lean#L18) |
| [BottomLayerEvaluation](BottomLayerEvaluation.lean) | Identification of the two descriptions of the range | [`bottomLayerOnGK_range`](BottomLayerEvaluation.lean#L81) |
| [IntrinsicBottomLayer](IntrinsicBottomLayer.lean) | Image of the right compact morphism in a subquotient | [`imageInQuotient_eq`](IntrinsicBottomLayer.lean#L37) |
| [LeftBottomLayer](LeftBottomLayer.lean) | The left compact morphism and the formulas for both images | [`leftBottomLayerMap`](LeftBottomLayer.lean#L85) |
| [BottomLayerMap](BottomLayerMap.lean) | The image in the selected quotient | [`selectedImage_eq`](BottomLayerMap.lean#L137) |
| [PrescribedPullback](PrescribedPullback.lean) | Exact image of every prescribed subspace under pullback | [`prescribed_pullback`](PrescribedPullback.lean#L30) |
| [LeftComparison](LeftComparison.lean) | Comparison on a prescribed compact type from the ambient comparison | [`comparesBottomLayers_of_ambient`](LeftComparison.lean#L51) |
| [LeftSelection](LeftSelection.lean) | Transfer of the selected constituent to left induction | [`ComparesBottomLayers.select`](LeftSelection.lean#L84) |
| [LeftCorrespondence](LeftCorrespondence.lean) | A left realization with the same bottom-layer image | [`exists_left_image`](LeftCorrespondence.lean#L45) |

## Lemmas and theorems

<details>
<summary>All 20 public lemmas and theorems in this folder</summary>

- **CompactSource** — [`compactOppositeEvaluation_generator`](CompactSource.lean#L95), [`compactSourceIso_generator`](CompactSource.lean#L115), [`compactInclusion_evaluation`](CompactSource.lean#L127), [`compactComparison_evaluation`](CompactSource.lean#L146)
- **BottomLayerSquare** — [`bottomLayerSquare`](BottomLayerSquare.lean#L18)
- **BottomLayerEvaluation** — [`bottomLayer_evaluation`](BottomLayerEvaluation.lean#L63), [`bottomLayerOnGK_range`](BottomLayerEvaluation.lean#L81)
- **IntrinsicBottomLayer** — [`imageInQuotient_eq`](IntrinsicBottomLayer.lean#L37)
- **LeftBottomLayer** — [`leftImageInQuotient_eq`](LeftBottomLayer.lean#L133), [`rightImageInQuotient_eq`](LeftBottomLayer.lean#L152)
- **BottomLayerMap** — [`selectedImage_eq`](BottomLayerMap.lean#L137)
- **PrescribedPullback** — [`prescribed_pullback`](PrescribedPullback.lean#L30), [`prescribed_image`](PrescribedPullback.lean#L67)
- **LeftComparison** — [`comparesBottomLayers_of_ambient`](LeftComparison.lean#L51)
- **LeftSelection** — [`compact_range_of_square`](LeftSelection.lean#L46), [`ComparesBottomLayers.select`](LeftSelection.lean#L84), [`selectedLeft_of_comparison`](LeftSelection.lean#L160)
- **LeftCorrespondence** — [`comparesBottomLayers`](LeftCorrespondence.lean#L36), [`exists_left_image`](LeftCorrespondence.lean#L45), [`selectedLeft_of_selected`](LeftCorrespondence.lean#L60)

</details>
