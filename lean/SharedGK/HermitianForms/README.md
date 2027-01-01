# Invariant Hermitian forms and signatures

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

The forms are conjugate-linear in the first variable and linear in the second.
Invariance under the pair, including its real structure, is expressed by the
[group and Lie identities](JointForms.lean#L26). The restricted Hermitian
dual $D$ consists of the rational vectors in the space of conjugate-linear
functionals, with the dual actions defined by conjugation.

## Hermitian duality

Let $K$ be the ambient compact group, $J$ the compact Levi group and $\mathfrak q$ the chosen parabolic. Assume the [Cartan hypotheses of Theorem 2.3](../../verification/README.md), and fix compatible conjugations and normalized left integrals for the linearly reductive groups $K$ and $J$. For $\mathfrak a\in\{\mathfrak g,\mathfrak k\}$ let $\mathcal B_{\mathfrak a}$ and $\Gamma_{\mathfrak a}$ denote the Bernstein and Zuckerman functors from $(\mathfrak a,J)$ to $(\mathfrak a,K)$. Let $U$ and $V$ denote restriction of the Lie algebra to $\mathfrak k$ at fixed group $K$ and $J$, respectively. Write $D_{\mathfrak a,G}$ for the restricted Hermitian dual for $G\in\{K,J\}$, namely the rational part of the space of conjugate-linear functionals, with the dual actions defined by the real structure. Restriction gives evaluation-preserving natural isomorphisms
```math
u\colon U D_{\mathfrak g,K}\longrightarrow D_{\mathfrak k,K} U,\qquad
v\colon V D_{\mathfrak g,J}\longrightarrow D_{\mathfrak k,J} V.
```
Here and below a contravariant functor applied to a morphism reverses its direction.

**Proposition (compatibility with restriction).** For $n\geq 0$ write $B_{\mathfrak a,n}=L_n\mathcal B_{\mathfrak a}$ and $Z_{\mathfrak a,n}=R^n\Gamma_{\mathfrak a}$. Denote the comparison with restriction by $\alpha_n\colon U B_{\mathfrak g,n}\simeq B_{\mathfrak k,n}V$ and $\beta_n\colon U Z_{\mathfrak g,n}\simeq Z_{\mathfrak k,n}V$. The natural Hermitian comparison
```math
\delta_{\mathfrak a,n}\colon D_{\mathfrak a,K} B_{\mathfrak a,n}
  \xrightarrow{\ \sim\ } Z_{\mathfrak a,n}D_{\mathfrak a,J}
```
satisfies, for every $(\mathfrak g,J)$-module $X$,
```math
\begin{aligned}
 Z_{\mathfrak k,n}(v_X)\circ \beta_{n,D_{\mathfrak g,J}X}
   \circ U(\delta_{\mathfrak g,n,X})
 &=\delta_{\mathfrak k,n,VX}\circ D_{\mathfrak k,K}(\alpha_{n,X}^{-1})
   \circ u_{B_{\mathfrak g,n}X}.
\end{aligned}
```

**Proof.** First consider the underived functors, omitting the index $n$. Under the adjunction for $\Gamma_{\mathfrak a}$ let $g_{\mathfrak a,X}$ be the transpose of $\delta_{\mathfrak a,X}$. Fix the decomposition of the compact coordinate coalgebra into finite-dimensional subcoalgebras used for both Bernstein functors. For each finite set $T$ of summands let $e_T$ be the corresponding local identity of the compact Hecke algebra. Write $w_{\mathfrak a,T}(x)$ for the class of $e_T\otimes x$ in the Bernstein module.

For $\eta\in D_{\mathfrak g,K}\mathcal B_{\mathfrak g}X$, put $\eta'=D_{\mathfrak k,K}(\alpha_X^{-1})u_{\mathcal B_{\mathfrak g}X}(\eta)$. By [evaluation on inducing generators](../../ClassicalFPP/HermitianGeneratorEvaluation.lean), there are finite sets $T_1$ and $T_2$ such that for $T\supseteq T_1\cup T_2$ and every $x\in X$,
```math
\begin{aligned}
g_{\mathfrak g,X}(\eta)(x)
 &=\eta(w_{\mathfrak g,T}(x))\\
 &=\eta'(w_{\mathfrak k,T}(x))
 =g_{\mathfrak k,VX}(\eta')(x).
\end{aligned}
```
The middle equality follows because $\alpha_X^{-1}$ carries the compact generator to the ambient generator and $u$ preserves evaluation. Since $v$ also preserves evaluation, the two transposes agree. The [adjunction identity](../../ClassicalFPP/HermitianRestrictionSquare.lean) gives the assertion for the underived functors.

Choose a projective resolution $P_\bullet$ of $X$. Its restriction $VP_\bullet$ is a projective resolution of $VX$ by [preservation of projectives](../LieInduction/README.md#restriction-of-projectives). The two restricted Hermitian duals of these resolutions are [injective resolutions of the respective duals](../../ClassicalFPP/PairHermitianDualResolution.lean#L41). The map induced by $v$ in each degree commutes with the coaugmentations by naturality. Apply the [underived identity in every degree](../../ClassicalFPP/HermitianRestrictionComplex.lean). Exactness of restriction and of restricted Hermitian duality identifies the resulting [maps on homology](../../ClassicalFPP/HermitianInductionCompactRestriction.lean) with the displayed maps, by [naturality of the resolution comparisons](../../ClassicalFPP/DerivedHermitianRestriction.lean). This proves the [proposition](../../ClassicalFPP/CohomologicalHermitianLieComparison.lean). $\square$

**Corollary.** Under these hypotheses there is an isomorphism
```math
D_{\mathfrak g,K}\mathcal L_{\mathfrak q,n}(Z)
  \simeq\mathcal R^n_{\mathfrak q}(D_{\mathfrak l,J}Z)
```
for each Levi module $Z$ and each $n\geq 0$.

**Proof.** Apply the Hermitian comparison in the proposition to the
opposite-induced module with normalized coefficient $Z^\#$.
The [duality of the normalized coefficient](../../ClassicalFPP/NormalizedLeviHermitianDual.lean)
and the [parabolic comparison](../../ClassicalFPP/NormalizedRightHermitianComparison.lean)
identify its restricted dual with the normalized rational coinduction of
$D_{\mathfrak l,J}Z$. Applying the right derived functor gives
[`exists_normalizedLeftDerivedHermitianDualIso`](../../ClassicalFPP/NormalizedCohomologicalHermitianDual.lean#L53). $\square$

## Inertia on a subspace

**Definition.** For a Hermitian form $h$ and a finite-dimensional subspace $A$
write $\mathrm{in}(h;A)=(p_A,q_A)$, where $p_A$ and $q_A$ are the
largest dimensions of subspaces of $A$ on which $h$ is positive definite
and negative definite, respectively. Compare such pairs componentwise.

**Lemma.** One has $p_A+q_A\leq\dim A$, with equality if $h|_A$ is
nondegenerate. If $f:A\to B$ is a linear map satisfying
$h'(fx,fy)=c\,h(x,y)$ with $c>0$, then
$\mathrm{in}(h;A)\leq\mathrm{in}(h';B)$.

**Proof.** A positive definite subspace meets a negative definite subspace
trivially. Taking the two maximal dimensions gives the
[dimension bound](DefiniteIndexBounds.lean#L42).
For a nondegenerate form the orthogonal positive and negative summands
exhaust the space by [`inertia_add_eq_finrank`](HermitianInertiaDimension.lean#L126).
On either kind of definite subspace the map $f$ is injective and preserves
the sign. This proves the inequalities. $\square$

For the selected simple constituent the
[normalization lemma](NormalizedForms.lean#L76)
gives one invariant Levi form for all matched types. The subspace on the
ambient side is the intersection of the isotypic component with the
[bottom-layer image](../BottomLayer/). Its restricted form may be singular.

## Lean sources

To import the first file, use `import SharedGK.HermitianForms.Hermitian`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [Hermitian](Hermitian.lean) | Compatibility of real points with the chosen presentation | [`point_realInclusion`](Hermitian.lean#L60) |
| [JointForms](JointForms.lean) | Invariant forms and the signature comparison on joint representations | [`jointSignatures_iff`](JointForms.lean#L83) |
| [LeviForms](LeviForms.lean) | Hermitian correspondence on the ambient and Levi objects | [`hermitianCorrespondence_iff`](LeviForms.lean#L86) |
| [NormalizedForms](NormalizedForms.lean) | A single normalization for all shifted types | [`SignatureInclusion.normalized`](NormalizedForms.lean#L76) |
| [Inertia](Inertia.lean) | Monotonicity of the positive and negative indices under a form embedding | [`BottomLayerFormEmbedding.inertia_le`](Inertia.lean#L49) |
| [HermitianInertiaDimension](HermitianInertiaDimension.lean) | Dimension formula for a nondegenerate Hermitian form | [`inertia_add_eq_finrank`](HermitianInertiaDimension.lean#L126) |
| [DefiniteIndexBounds](DefiniteIndexBounds.lean) | Dimension bound for a possibly singular form | [`inertia_add_le_finrank`](DefiniteIndexBounds.lean#L42) |
| [SignatureIndices](SignatureIndices.lean) | The two indices on the intersection with the bottom layer | [`SignatureComparison.inclusion`](SignatureIndices.lean#L63) |
| [IsoIsotypic](IsoIsotypic.lean) | Invariance of isotypic subspaces and their signatures under isomorphisms | [`isotypic_inertia`](IsoIsotypic.lean#L52) |

## Lemmas and theorems

<details>
<summary>All 24 public lemmas and theorems in this folder</summary>

- **Hermitian** — [`point_realInclusion`](Hermitian.lean#L60)
- **JointForms** — [`isHermitian_iff_hermitianOn`](JointForms.lean#L36), [`jointHermiticity_iff`](JointForms.lean#L52), [`jointSignatures_iff`](JointForms.lean#L83)
- **LeviForms** — [`isLeviForm_iff`](LeviForms.lean#L44), [`hermitianCorrespondence_iff`](LeviForms.lean#L86), [`signatureComparison_iff`](LeviForms.lean#L102)
- **NormalizedForms** — [`inertia_real_smul_of_pos`](NormalizedForms.lean#L19), [`BottomLayerFormEmbedding.scalar_pos`](NormalizedForms.lean#L31), [`IsLeviForm.real_smul`](NormalizedForms.lean#L54), [`SignatureInclusion.normalized`](NormalizedForms.lean#L76)
- **Inertia** — [`definiteDimensions_bounded`](Inertia.lean#L30), [`inertia_mono`](Inertia.lean#L36), [`BottomLayerFormEmbedding.inertia_le`](Inertia.lean#L49), [`HermitianSignatureDecomposition.inertia_eq`](Inertia.lean#L91)
- **HermitianInertiaDimension** — [`exists_hermitianSignatureDecomposition`](HermitianInertiaDimension.lean#L116), [`inertia_add_eq_finrank`](HermitianInertiaDimension.lean#L126)
- **DefiniteIndexBounds** — [`definiteIndex_attained`](DefiniteIndexBounds.lean#L16), [`finrank_le_definiteIndex`](DefiniteIndexBounds.lean#L25), [`inertia_add_le_finrank`](DefiniteIndexBounds.lean#L42)
- **SignatureIndices** — [`finite_isotypic`](SignatureIndices.lean#L16), [`SignatureComparison.inclusion`](SignatureIndices.lean#L63)
- **IsoIsotypic** — [`map_isotypic_eq`](IsoIsotypic.lean#L40), [`isotypic_inertia`](IsoIsotypic.lean#L52)

</details>
