# Rational actions and compact real forms

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. For
$a\in\mathbb C[K]$ let $\operatorname{ev}_k(a)=a(k)$, and write $A$ for
a specified algebra of coordinates as in [the definition of a presentation](../Modules/).

**Lemma.** Fix an algebraic presentation $R$ of a coefficient system $P$ and write $H$ for the resulting Harish–Chandra pair. Let $X$ be an object of $\mathrm{GK}(H)$ with compact action $\pi_X$. There is a unique $A$-coaction $c_X$ on $X$ such that
$$
(\operatorname{id}_X\otimes\operatorname{ev}_k)c_X(v)=\pi_X(k)v
\quad(k\in K,\ v\in X),
$$
where $\operatorname{ev}_k$ denotes evaluation at $k$ under the identification $A\simeq\mathbb C[K]$. A linear map $f:X\to Y$ between two such objects intertwines the compact actions if and only if $(f\otimes\operatorname{id}_A)c_X=c_Y f$.

**Proof.** The rationality of $\pi_X$ gives the coaction by the equivalence for rational representations of $K$. Transport the coefficient factor along $\mathbb C[K]\simeq A$. For uniqueness, fix $v$ and write the difference of the two proposed values at $v$ as $\sum_i v_i\otimes a_i$ with the $v_i$ linearly independent. Evaluation at each $k$ annihilates this tensor, so $\operatorname{ev}_k(a_i)=0$ for all $i$ and all $k$. Separation by the complex points gives $a_i=0$ for each $i$. The same argument applied to $(f\otimes\operatorname{id}_A)c_X(v)-c_Y(fv)$ proves the assertion about intertwiners. $\square$

The results on the coordinate ring of $K$ are [`rational_iff_unique_coaction`](ComplexPoints.lean#L88)
and [`colinear_iff`](../Modules/Admissibility.lean#L84). The equivalence of rational representations
and right comodules is the [ABPTV equivalence](../../vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Comodules.lean).

## Restriction to a compact real form

**Proposition.** Fix a complexified pair for a compact Lie group $K_0$
mapping to a real Lie group $G_0$, with complex algebraic group $K$ and
$\mathfrak g=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(G_0)$, as in
[the extension theorem](RealPoints.lean#L65).
Fix a $K_0$-action $\rho$ and a complex Lie action $\sigma$ on the same space.
There is a unique rational $K$-action extending $\rho$ and making these actions a
module for $H$ if and only if $\rho$ is smooth and locally finite and satisfies
the covariance and differential identities for $\sigma$.
The extension is a Harish–Chandra module precisely when, in addition,
$\rho$ is admissible and $\sigma$ is finitely generated.

**Proof.** The given complexification identifies smooth locally finite
$K_0$-representations with restrictions of rational $K$-representations.
The adjoint action restricts to the complexified group adjoint action,
and the infinitesimal inclusion is the complexified differential.
Consequently the two compatibility identities give the required extension
by [`compatible_iff_unique_action`](RealPoints.lean#L65). The compact multiplicities
agree by the admissibility theorem for the same complexification. The Lie action
is unchanged. This proves [`harishChandra_iff_unique_action`](RealPoints.lean#L97). $\square$

## Lean sources

To import the first file, use `import SharedGK.RationalRepresentations.SeparatingPoints`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [SeparatingPoints](SeparatingPoints.lean) | Detection of colinearity by a separating family of points | [`colinear_of_separatingPoints`](SeparatingPoints.lean#L103) |
| [ComplexPoints](ComplexPoints.lean) | Existence and uniqueness of the coaction of a rational representation | [`rational_iff_unique_coaction`](ComplexPoints.lean#L88) |
| [Points](Points.lean) | Pullback of points along the map of coordinate rings | [`pointPullback`](Points.lean#L10) |
| [Reductivity](Reductivity.lean) | Transfer of complete reducibility to the coefficient coalgebra | [`linearReductivity`](Reductivity.lean#L38) |
| [SmoothRestriction](SmoothRestriction.lean) | Smooth compact action and the two compatibility identities | [`SmoothCompactCompatibility`](SmoothRestriction.lean#L36) |
| [RealPoints](RealPoints.lean) | Unique algebraic extension from the given compact real form | [`harishChandra_iff_unique_action`](RealPoints.lean#L97) |
| [MatrixCoefficientMap](MatrixCoefficientMap.lean) | Matrix coefficients as a morphism to the regular comodule | [`matrixCoefficientHom`](MatrixCoefficientMap.lean#L14) |
| [StandardCoordinates](StandardCoordinates.lean) | Presentation on the original coordinate algebra | [`standardPresentation`](StandardCoordinates.lean#L15) |
| [CanonicalCoordinates](CanonicalCoordinates.lean) | Recovery of the original coaction after evaluation on points | [`original_coaction`](CanonicalCoordinates.lean#L21) |
| [SmallHopf](SmallHopf.lean) | Realization of the subgroup coordinate ring as a quotient | [`quotientEquiv`](SmallHopf.lean#L29) |
| [SmallPresentation](SmallPresentation.lean) | Construction of the compact Levi presentation | [`leviGroupPresentation`](SmallPresentation.lean#L93) |

## Lemmas and theorems

<details>
<summary>All 24 public lemmas and theorems in this folder</summary>

- **SeparatingPoints** — [`tensor_eq_of_separating_functionals`](SeparatingPoints.lean#L18), [`exists_tensor_preimage_of_separating_components`](SeparatingPoints.lean#L40), [`finsupp_components_separate`](SeparatingPoints.lean#L78), [`tensor_eq_of_separatingPoints`](SeparatingPoints.lean#L97), [`colinear_of_separatingPoints`](SeparatingPoints.lean#L103), [`restriction_irreducible`](SeparatingPoints.lean#L170), [`continuous_restriction_orbit`](SeparatingPoints.lean#L184)
- **ComplexPoints** — [`separates`](ComplexPoints.lean#L29), [`action_apply`](ComplexPoints.lean#L59), [`rational`](ComplexPoints.lean#L62), [`hasDifferential`](ComplexPoints.lean#L65), [`rational_iff_unique_coaction`](ComplexPoints.lean#L88)
- **Reductivity** — [`semisimple`](Reductivity.lean#L15), [`reductive_of_linearlyReductive`](Reductivity.lean#L22), [`linearReductivity`](Reductivity.lean#L38)
- **RealPoints** — [`smoothCompatibility`](RealPoints.lean#L53), [`compatible_iff_unique_action`](RealPoints.lean#L65), [`isGKModule_iff_smoothCompatibility`](RealPoints.lean#L77), [`isHarishChandraModule_iff_smoothCompatibility`](RealPoints.lean#L88), [`harishChandra_iff_unique_action`](RealPoints.lean#L97)
- **CanonicalCoordinates** — [`same_standard`](CanonicalCoordinates.lean#L16), [`original_coaction`](CanonicalCoordinates.lean#L21)
- **SmallHopf** — [`reductive_small`](SmallHopf.lean#L59), [`reductive_subalgebra`](SmallHopf.lean#L72)

</details>
