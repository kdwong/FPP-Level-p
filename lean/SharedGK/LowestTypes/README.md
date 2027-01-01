# Lowest types and the selected constituent

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Adopt the [notation and hypotheses of Theorem 2.3](../../verification/README.md#the-proper-parabolic).
In particular, write $\mathfrak t$ for the compact Cartan subalgebra and
$\mathfrak p$ for the negative eigenspace of the Cartan involution.
Fix a lowest $K$-type $\delta$ of highest weight $\mu$ in the simple
Harish–Chandra module $Y$. With the compatible positive system, let $a$
be the orthogonal projection of $\mu+2\rho_c-\rho$ to the closed positive
chamber. Here $\rho_c$ and $\rho$ are the half-sums of the compact and
full positive roots, respectively. Assume $\mathfrak q\supseteq\mathfrak q_a$,
where $\mathfrak q_a$ is the parabolic defined by $a$.
The Levi projection $\lambda_a^L$ is the analogous chamber projection
with the Levi positive systems.

## The correspondence

Write $H$ and $J$ for the algebraic pairs of the group and its Levi subgroup.
Let $b$ denote the [right bottom-layer morphism](../BottomLayer/DirectBottomLayer.lean#L61)
for the inducing object $W$. Write $\rho(\mathfrak u)$ for the half-sum of the
nilradical roots and $2\rho(\mathfrak u\cap\mathfrak p)$ for the weight on
$\mathfrak t$ of the determinant of $\mathfrak u\cap\mathfrak p$.
The relation `ClassicalFPP.ABPTV.Corresponds` on objects $W$ of $\mathrm{HC}(J)$ requires that $W$ be simple and that there exist the highest weight $\xi$ of a lowest type of $W$, an infinitesimal-character parameter $\Lambda$ of $W$, and morphisms
```math
S \xrightarrow{i} \mathcal R^s_{\mathfrak q}(W),\qquad S\xrightarrow{q}Y,
\qquad s=\dim(\mathfrak u\cap\mathfrak k),
```
with $i$ monic and $q$ epic in the ambient category. The identities on the parameters are
```math
\mu=\xi+2\rho(\mathfrak u\cap\mathfrak p),\qquad
\lambda_a^L(\xi)=a-\rho(\mathfrak u)|_{\mathfrak t},\qquad
\chi_Y=\chi_{\Lambda+\rho(\mathfrak u)}.
```
Translation by $2\rho(\mathfrak u\cap\mathfrak p)$ must carry the set of highest weights of lowest types of $W$ onto the analogous set for $Y$. For every lowest type of $W$ there must be an injection of its isotypic space into the corresponding isotypic space of $Y$ with image in $q(i^{-1}(\mathrm{im}\, b))$.

For the inducing object let $\gamma$ denote conjugation on the Levi algebra and $\sigma$ the corresponding conjugation on the algebraic compact Levi group. If the two actions are $\pi$ and $\rho$, an invariant Hermitian form $d$, conjugate-linear in its first argument, satisfies
```math
d(\pi(X)v,w)=-d(v,\pi(\gamma X)w),\qquad
d(\rho(\sigma k)v,\rho(k)w)=d(v,w).
```
The condition `IsLeviForm` also requires nondegeneracy. Hermiticity and the simultaneous comparison of forms are conclusions of the theorem. Neither is imposed in `Corresponds`.

For the left derived functor, replace $\mathcal R^s_{\mathfrak q}$ by $\mathcal L_{\mathfrak q,s}$ and $b$ by the [left compact bottom-layer morphism](../BottomLayer/LeftBottomLayer.lean) in this definition. This gives [`CorrespondsLeft`](../BottomLayer/LeftSelection.lean). The [comparison of bottom layers](../BottomLayer/LeftCorrespondence.lean) and the [pullback of a selected quotient](../BottomLayer/PrescribedPullback.lean) give a left realization with exactly the same image in $Y$.

**Theorem.** With these hypotheses, there is a corresponding Levi object
$W$, unique up to isomorphism. Among the simple subquotients of left
induction from $W$ containing $\delta$, the isomorphism class of $Y$ is
unique. The equivalence of Hermiticity holds for this same $W$.

**Proof.** Apply the [algebraic form of the theorem](../../AlgebraicFPP/HCTheorem23.lean#L162).
Pass to Harish–Chandra objects by [`selectedHC_of_statement`](HCTheorem.lean#L62)
and [`selected_of_selectedHC`](Correspondence.lean#L43). This gives the two
[weight identities](LeviWeights.lean#L50), the shift of infinitesimal
character, and [both implications on lowest types](LeviWeights.lean#L59).
The [subquotient comparison](../BottomLayer/) carries the right realization
to the left one, preserving its bottom-layer image. The reverse inclusion
in [`ComparesBottomLayers.select`](../BottomLayer/LeftSelection.lean#L84) carries any competing
realization back to the right, so both uniqueness assertions follow from
their right-hand counterparts. This proves [`theorem23_left`](../../AlgebraicFPP.lean#L107). $\square$

**Remark.** The [criterion in terms of resolutions](GoodRange.lean#L68)
holds in each degree. When the induced object itself is simple, a simple
subquotient is isomorphic to it by [`IsSubquotient.nonempty_iso`](GoodRange.lean#L22).
The [application in the good range](../../AlgebraicFPP/HCSectionThree.lean#L27)
uses an additional irreducibility hypothesis.

## Lean sources

To import the first file, use `import SharedGK.LowestTypes.AmbientObject`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [AmbientObject](AmbientObject.lean) | The underlying joint action of an ambient Harish–Chandra object | [`ambientJoint_hc`](AmbientObject.lean#L27) |
| [AlgebraicActions](AlgebraicActions.lean) | Uniqueness of the simple constituent containing the prescribed compact type | [`unique_joint_constituent`](AlgebraicActions.lean#L66) |
| [InducingObject](InducingObject.lean) | Reconstruction of the corresponding Levi datum | [`corresponds_has_datum`](InducingObject.lean#L45) |
| [LeviWeights](LeviWeights.lean) | The lowest weights, the projected parameter and the infinitesimal character | [`WeightIdentities`](LeviWeights.lean#L50) |
| [ReadSelection](ReadSelection.lean) | Recovery of the subquotient diagram with its compact image | [`readSelection_image`](ReadSelection.lean#L57) |
| [Correspondence](Correspondence.lean) | Selection in the ambient and Levi Harish–Chandra categories | [`selected_of_selectedHC`](Correspondence.lean#L43) |
| [HCTheorem](HCTheorem.lean) | Passage from the general statement to Harish–Chandra objects | [`selectedHC_of_statement`](HCTheorem.lean#L62) |
| [BottomLayer](BottomLayer.lean) | The joint-action formulation for the given algebraic pairs | [`jointStatement_of_statement`](BottomLayer.lean#L125) |
| [CanonicalBottomLayer](CanonicalBottomLayer.lean) | The proper and full cases on the groups of complex points | [`selected_on_points`](CanonicalBottomLayer.lean#L27) |
| [GoodRange](GoodRange.lean) | Identification of the condition on resolutions with derived induction | [`isCohomologicallyInduced_iff_hc`](GoodRange.lean#L68) |

## Lemmas and theorems

<details>
<summary>All 21 public lemmas and theorems in this folder</summary>

- **AmbientObject** — [`ambientJoint_hc`](AmbientObject.lean#L27)
- **AlgebraicActions** — [`occurs_iff_containsType`](AlgebraicActions.lean#L21), [`lowest_joint_iff`](AlgebraicActions.lean#L54), [`unique_joint_constituent`](AlgebraicActions.lean#L66)
- **InducingObject** — [`corresponds_has_datum`](InducingObject.lean#L45)
- **LeviWeights** — [`lowestLevi_iff`](LeviWeights.lean#L33), [`weightIdentities`](LeviWeights.lean#L71), [`lowestCorrespondence`](LeviWeights.lean#L81)
- **ReadSelection** — [`readSelection_image`](ReadSelection.lean#L57)
- **Correspondence** — [`selected_of_selectedHC`](Correspondence.lean#L43)
- **HCTheorem** — [`selectedHC_of_statement`](HCTheorem.lean#L62)
- **BottomLayer** — [`SelectedConstituent.of_same_subquotients`](BottomLayer.lean#L48), [`selected_of_statement`](BottomLayer.lean#L59), [`full_of_statement`](BottomLayer.lean#L91), [`jointStatement_of_statement`](BottomLayer.lean#L125)
- **CanonicalBottomLayer** — [`selected_on_points`](CanonicalBottomLayer.lean#L27), [`full_on_points`](CanonicalBottomLayer.lean#L45)
- **GoodRange** — [`IsSubquotient.of_nonzero`](GoodRange.lean#L17), [`IsSubquotient.nonempty_iso`](GoodRange.lean#L22), [`isCohomologicallyInduced_iff`](GoodRange.lean#L55), [`isCohomologicallyInduced_iff_hc`](GoodRange.lean#L68)

</details>
