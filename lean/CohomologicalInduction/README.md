# Formalized properties of cohomological induction

[Results and proofs](../CohomologicalInduction.md#results-and-proofs) · [Subject index](../SharedGK/README.md) · [Use in another project](../CohomologicalInduction.md#use-in-another-lean-project)

The [separate library](lakefile.toml) and the formalization of the paper use
the same sources. The entries below give the hypotheses and conclusions of
the principal results. Each entry links to a mathematical proof and the
corresponding declarations. The [verification record](../verification/README.md)
lists the statements of Theorem 2.3 and the checks on their dependencies.

- [Algebraic modules](#algebraic-modules) (1–4)
- [Adjunctions and derived functors](#adjunctions-and-derived-functors) (5–10)
- [Parabolic induction](#parabolic-induction) (11–16)
- [Lowest types and signatures](#lowest-types-and-signatures) (17–21)

## Definitions

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. Thus $K$ is a
complex reductive algebraic group acting algebraically by Lie automorphisms
on a finite-dimensional complex Lie algebra $\mathfrak g$. Write $\iota$ for
the equivariant embedding of $\mathfrak k=\operatorname{Lie}(K)$ into
$\mathfrak g$. The differential of the action at $Y\in\mathfrak k$ is
$\operatorname{ad}(\iota Y)$. We use
[ABPTV’s category](../vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Category.lean)
$\mathrm{GK}(H)$ of modules satisfying the
[compatibility identities](../CohomologicalInduction.md#definitions).
A compact type means a finite-dimensional irreducible rational representation of
the compact factor $K$. A module $X$ is **admissible** if
$\dim_{\mathbb C}\operatorname{Hom}_K(T,X)<\infty$ for every compact type $T$.
An admissible module finitely generated over $U(\mathfrak g)$ is a
**Harish–Chandra module**.

A Lie subalgebra is **stable** for a pair if it contains the image of the
compact Lie algebra and is invariant under the compact group. A **compatible
homomorphism** $r:J\to K$ at fixed $\mathfrak g$ is algebraic, identifies
the $J$-action on $\mathfrak g$ with the restriction of the $K$-action, and
satisfies $\iota_J=\iota_K\circ dr$. Use stable subalgebras
$\mathfrak l\subseteq\mathfrak q\subseteq\mathfrak g$ for $(\mathfrak g,J)$
and an equivariant Lie retraction $p:\mathfrak q\to\mathfrak l$.
An **opposed** retraction is such a retraction from another stable subalgebra
$\overline{\mathfrak q}$ with
$$
\mathfrak q\cap\overline{\mathfrak q}=\mathfrak l,\qquad
\mathfrak q+\overline{\mathfrak q}=\mathfrak g.
$$
Set $\mathfrak u=\ker p$ and $Z^\#=Z\otimes\bigwedge^{\dim\mathfrak u}\mathfrak u$
for an $(\mathfrak l,J)$-module $Z$. Write $I(Z)$ and $D(Z)$ for
ordinary induction from $\overline{\mathfrak q}$ and rational coinduction
from $\mathfrak q$, respectively, of $Z^\#$ inflated along the corresponding
retraction. Only the left construction requires the opposed retraction.

## Algebraic modules

### 1. The category of a pair

A morphism is a complex linear map intertwining both actions. An isomorphism
exists precisely when such a map can be chosen bijective. The finite generation
and admissibility conditions on the two actions characterize the objects of
the Harish–Chandra subcategory.

[Proof](../SharedGK/Modules/) · [`nonempty_iso_iff`](../SharedGK/Modules/Representations.lean#L64) · [`isHC_iff`](../SharedGK/Modules/Representations.lean#L34)

### 2. Rational actions and real forms

For an algebraic presentation with separating complex points, a rational action
determines a unique right coaction of the coordinate algebra. For the
[complexification of a compact real group](../SharedGK/RationalRepresentations/RealPoints.lean),
an action of the real group extends uniquely to a compatible rational action
precisely when it is smooth and locally finite and satisfies covariance and
the differential identity. Finite multiplicities and finite generation give
the corresponding Harish–Chandra criterion.

[Proof](../SharedGK/RationalRepresentations/) · [`rational_iff_unique_coaction`](../SharedGK/RationalRepresentations/ComplexPoints.lean#L88) · [`compatible_iff_unique_action`](../SharedGK/RationalRepresentations/RealPoints.lean#L65) · [`harishChandra_iff_unique_action`](../SharedGK/RationalRepresentations/RealPoints.lean#L97)

### 3. Finite multiplicities and subquotients

If $X$ is admissible, $\operatorname{Hom}_K(T,X)$ is finite dimensional
for every finite-dimensional rational $T$. Every subquotient is admissible.
Every simple subquotient is a Harish–Chandra module.

[Proof](../SharedGK/Subquotients/) · [`finite_hom_finite_source`](../SharedGK/Subquotients/FiniteSources.lean#L106) · [`harishChandra_of_simple_subquotient`](../SharedGK/Subquotients/Subquotients.lean#L41)

### 4. The Hecke algebra

Choose the decomposition of the compact coordinate coalgebra into its
finite-dimensional simple summands. The corresponding finite sums of
isotypic projections form local identities. A Hecke action comes from an
algebraic module exactly when each vector is fixed by every sufficiently
large such sum. The intertwining maps for this action are precisely those
of the pair.

[Proof](../SharedGK/HeckeAlgebras/) · [`heckeAction_local`](../SharedGK/HeckeAlgebras/Hecke.lean#L44) · [`heckeAction_ofHeckeAction`](../SharedGK/HeckeAlgebras/Hecke.lean#L94) · [`heckeHomEquiv`](../SharedGK/HeckeAlgebras/Hecke.lean#L62)

## Adjunctions and derived functors

### 5. Lie induction and coinduction

For a stable subalgebra $\mathfrak h$ at fixed $K$, restriction has left
adjoint $U(\mathfrak g)\otimes_{U(\mathfrak h)}(-)$ and right adjoint
rational coinduction. Both induction and restriction are exact.
Restriction carries injectives to injectives.
For presentations with a compact subpair, separating points and a normalized
left integral, rational coinduction is exact and restriction carries
projectives to projectives.

[Adjunctions](../SharedGK/LieInduction/) · [`inductionAdjunction`](../SharedGK/LieInduction/Lie.lean#L205) · [`coinductionAdjunction`](../SharedGK/LieInduction/Stable.lean#L90) · [`restriction_preservesInjectives`](../SharedGK/LieInduction/LieExact.lean#L105) · [Restriction of projectives](../SharedGK/LieInduction/README.md#restriction-of-projectives)

### 6. The Bernstein and Zuckerman adjunctions

For a compatible $r:J\to K$, ordinary restriction has right adjoint
$\Gamma$. Let $A$ and $B$ be the Hecke algebras of $(\mathfrak g,K)$ and
$(\mathfrak g,J)$. With the right $B$-action on $A$ induced by $r$,
the Bernstein functor $\Pi=A\otimes_B(-)$ is left adjoint to completed
restriction, the locally unital part of $\operatorname{Hom}_A(A,-)$.

[Proof](../SharedGK/CompactFunctors/) · [`zuckermanAdjunction`](../SharedGK/CompactFunctors/CompactRestriction.lean#L73) · [`bernsteinAdjunction`](../SharedGK/CompactFunctors/BernsteinAdjunction.lean#L102)

### 7. Resolutions

Every object in the ambient abelian category admits an injective resolution
and a projective resolution, with the
[size conventions for the coefficient spaces](../SharedGK/Resolutions/README.md).
No admissibility assumption is required on the terms of either resolution.

[Proof](../SharedGK/Resolutions/) · [`injectiveResolution`](../SharedGK/Resolutions/Injectives.lean#L71) · [`projectiveResolution`](../SharedGK/Resolutions/Projectives.lean#L87)

### 8. Twists and normalized induction

A character of a pair consists of an algebraic character and an invariant
Lie character extending its differential. Twisting is an exact equivalence.
Twists compatible under $r$ commute with $R^n\Gamma$. The determinant of
$\mathfrak u$ contributes $\operatorname{tr}(\operatorname{ad}(Y)|_{\mathfrak u})$
to the action of $Y\in\mathfrak l$ in both inflations. For every $n\geq 0$
the normalized functors are
$$
\mathcal L_{\mathfrak q,n}(Z)=L_n\Pi(I(Z)),\qquad
\mathcal R^n_{\mathfrak q}(Z)=R^n\Gamma(D(Z)).
$$

[Twist proof](../SharedGK/CharacterTwists/) · [Inflation proof](../SharedGK/Normalization/) · [`leftCohomologicalInduction`](../SharedGK/DerivedFunctors/Derived.lean#L24) · [`rightCohomologicalInduction`](../SharedGK/DerivedFunctors/RightDerived.lean#L23)

### 9. Change of compact group and finite multiplicities

If $\mathfrak h$ is stable for both pairs, restriction to $\mathfrak h$
commutes with $R^n\Gamma$ by a natural isomorphism. For the compatible
coordinate presentations with separating points and linearly reductive
compact factors, $R^n\Gamma$ carries modules with finite $J$-multiplicities
to modules with finite $K$-multiplicities.

[Proof](../SharedGK/DerivedFunctors/README.md#restriction-and-compact-change) · [`changeRightZuckerman`](../SharedGK/DerivedFunctors/CompactBaseChange.lean#L80) · [`finite_zuckermanDerived_compactHom`](../ClassicalFPP/DerivedZuckermanFiniteMultiplicity.lean#L98)

### 10. The identity compact map

For $r=\operatorname{id}_K$ the functors $L_n\Pi$ and $R^n\Gamma$ vanish
in every positive degree. If also
$\mathfrak q=\overline{\mathfrak q}=\mathfrak l=\mathfrak g$,
both normalized functors in degree zero are naturally isomorphic
to the identity.

[Proof](../SharedGK/FullParabolic/) · [`leftInduction_succ`](../SharedGK/FullParabolic/FixedCompactGroup.lean#L63) · [`rightInduction_succ`](../SharedGK/FullParabolic/FixedCompactGroup.lean#L59) · [`leftInductionIso`](../SharedGK/FullParabolic/FullLeft.lean#L36) · [`inductionIso`](../SharedGK/FullParabolic/FullParabolic.lean#L105)

## Parabolic induction

For entries 11–20 assume the [Cartan and parabolic hypotheses](../SharedGK/ParabolicPairs/README.md#hypotheses-for-the-proper-parabolic).
In particular, $\mathfrak q$ is a proper $\theta$-stable parabolic,
$J=K\cap L$ is the compact Levi group, $\mathfrak j=\operatorname{Lie}(J)$,
$\mathfrak p$ is the negative eigenspace of $\theta$, and
$S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$.
Write $\rho_{\mathfrak u}$ for the half-sum of the nilradical roots and
$\chi_\lambda$ for the infinitesimal character of parameter $\lambda$.
The Levi projections are opposed and $\ker p$ is the nilradical of $\mathfrak q$.

### 11. Ordinary comparison and infinitesimal character

There is a unique morphism $j_Z:I(Z)\to D(Z)$ whose evaluation at $1$
on $1\otimes z$ is $z$. If $Z$ has infinitesimal character $\chi_\lambda$,
then $I(Z)$ and $D(Z)$ have character $\chi_{\lambda+\rho_{\mathfrak u}}$.
Under the connectedness and point-separation hypotheses the same character
acts on every subquotient of $\mathcal R^n_{\mathfrak q}(Z)$.

[Proof](../SharedGK/Normalization/README.md#the-ordinary-comparison-for-a-parabolic) · [`oppositeComparison_generator`](../SharedGK/Normalization/OppositeComparison.lean#L62) · [`rightCohomologicalSubquotient_hasInfinitesimalCharacter`](../ClassicalFPP/RightCohomologicalSubquotientCharacter.lean#L110)

### 12. Relative complexes and vanishing

For a compact type $T$ the multiplicity spaces of $T$ on the left and
right are respectively
$$
H_n(\mathfrak k,J;I(Z)\otimes T^\vee),\qquad
H^n(\mathfrak k,J;D(Z)\otimes T^\vee),
$$
where $T^\vee$ is the contragredient restricted to $J$.
Left induction vanishes for $n>S$ and right induction for $n>2S$.
For admissible $Z$ with the compatible real structure on the pairs,
right induction vanishes for $n>S$ as well.

[Proof of the formulas](../SharedGK/DerivedFunctors/README.md#compact-multiplicities) · [Proof of vanishing](../SharedGK/DerivedFunctors/README.md#vanishing-above-the-middle-degree) · [`leftCohomologicalInduction_isZero_above_degree`](../ClassicalFPP/LeftCohomologicalVanishing.lean#L35) · [`rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity`](../ClassicalFPP/RightCohomologicalVanishing.lean#L175)

### 13. Induction in stages

Let $a$ be dominant and let its parabolic $\mathfrak q_a$ be contained
in $\mathfrak q$. Put $\mathfrak r=\mathfrak q_a\cap\mathfrak l$.
For a Harish–Chandra coefficient of the Levi of $\mathfrak q_a$ with
specified infinitesimal character, right induction for $\mathfrak q_a$
is isomorphic to successive right induction for $\mathfrak r$ and
$\mathfrak q$. In each step the degree equals the dimension of the
compact part of the corresponding nilradical.

[Proof](../SharedGK/ParabolicPairs/README.md#induction-in-stages) · [`projectedRightInductionStagesIsoObj`](../ClassicalFPP/NestedRelativeRightVanishing.lean#L233)

### 14. The middle degree

A trivialization of the dual of the top exterior power of
$\mathfrak k/\mathfrak j$ gives a natural isomorphism $L_S\Pi\simeq R^S\Gamma$
with the prescribed restriction to $\mathfrak k$. Applied to $I(Z)$
and followed by $R^S\Gamma(j_Z)$, this gives the comparison morphism
from $\mathcal L_{\mathfrak q,S}(Z)$ to $\mathcal R^S_{\mathfrak q}(Z)$.

[Proof](../SharedGK/Comparison/README.md#the-middle-degree-comparison) · [`exists_bernsteinZuckermanMiddle_ambientNatIso`](../ClassicalFPP/BernsteinZuckermanAmbientComparison.lean#L281) · [`hasAmbientComparison`](../SharedGK/Comparison/AmbientMiddle.lean#L33)

### 15. Restricted Hermitian duality

Use compatible real structures on the pairs. Write $X^h$ for the rational
part of the conjugate-linear dual of $X$ with the contragredient actions.
For each $n\geq 0$ the comparison
$$
(\mathcal L_{\mathfrak q,n}(Z))^h\simeq\mathcal R^n_{\mathfrak q}(Z^h)
$$
is obtained from the Hermitian comparison for the compact functors.
The latter comparison commutes with restriction to $\mathfrak k$.

[Proof](../SharedGK/HermitianForms/README.md#hermitian-duality) · [`exists_normalizedLeftDerivedHermitianDualIso`](../ClassicalFPP/NormalizedCohomologicalHermitianDual.lean#L53)

### 16. The weakly good range

Suppose $\operatorname{Re}\langle\lambda+\rho_{\mathfrak u},\alpha^\vee\rangle\geq 0$
for every nilradical root $\alpha$ and suppose $Z$ is simple of
character $\chi_\lambda$. Then $I(Z)$ is irreducible. If in addition $Z$
is admissible and has a nondegenerate invariant Hermitian form, then $j_Z$
is an isomorphism and $\mathcal R^S_{\mathfrak q}(Z)$ is Hermitian self-dual.
The conclusion that this derived module admits a nondegenerate invariant
Hermitian form uses irreducibility of the derived module as a hypothesis.

[Proof](../SharedGK/Comparison/README.md#the-weakly-good-range) · [`normalizedOppositeInduced_isIrreducible`](../ClassicalFPP/NormalizedOppositeIrreducibility.lean#L46) · [`exists_rightCohomologicalInductionHermitianSelfDual`](../ClassicalFPP/GoodRangeCohomologicalHermitian.lean#L127)

## Lowest types and signatures

### 17. The image in a subquotient

Let $b$ be the compact bottom-layer map, and let
$M\xleftarrow{i}N\xrightarrow{p}X$ present a simple subquotient of an
induced module, with $i$ monic and $p$ epic. Put $I=p(i^{-1}(\operatorname{im}b))$.
Under the weight and occurrence hypotheses of the
[lowest-type correspondence](../verification/README.md#the-proper-parabolic),
the comparison in entry 14 carries the left compact image onto the right
one. A right realization admits a left realization with the same subspace
$I\subseteq X$.

[Proof](../SharedGK/BottomLayer/README.md#the-subquotient-image) · [`prescribed_pullback`](../SharedGK/BottomLayer/PrescribedPullback.lean#L30) · [`exists_left_image`](../SharedGK/BottomLayer/LeftCorrespondence.lean#L45)

### 18. The selected constituent

Let $\mu$ be the highest weight of a lowest type $\delta$ of a simple
Harish–Chandra module $X$. With the compatible positive systems of
[Theorem 2.3](../verification/README.md), let $a=\lambda_a(\mu)$ be the
chamber projection of $\mu+2\rho_c-\rho$, where $\rho_c$ and $\rho$
are the compact and full half-sums of positive roots. Assume
$\mathfrak q_a\subseteq\mathfrak q$. There is a corresponding simple
Levi module $Z$, unique up to isomorphism. The unique simple subquotient
of $\mathcal L_{\mathfrak q,S}(Z)$ containing $\delta$, up to isomorphism,
is $X$. Translation by the weight $\nu$ of $\det(\mathfrak u\cap\mathfrak p)$
carries the highest weights of lowest types of $Z$ onto those of $X$.
The two modules are Hermitian simultaneously.

[Proof](../SharedGK/LowestTypes/README.md#the-correspondence) · [`WeightIdentities`](../SharedGK/LowestTypes/LeviWeights.lean#L50) · [`LowestCorrespondence`](../SharedGK/LowestTypes/LeviWeights.lean#L59) · [`theorem23_left`](../AlgebraicFPP.lean#L107)

### 19. Signature on a space of copies

For a compact type $V$, write $M_X(V)=\operatorname{Hom}_K(V,X)$ and
$M_I(V)=\{f\in M_X(V):f(V)\subseteq I\}$. For a nondegenerate invariant
Hermitian form $h$ on $X$ and a positive definite invariant form $a_V$
on $V$, there is a nondegenerate Hermitian form $h_V$ determined by
$h(fv,gw)=h_V(f,g)a_V(v,w)$. Its positive and negative indices are
independent of $a_V$ and sum to $\dim M_X(V)$. The two indices on the
isotypic space are $\dim V$ times the corresponding indices on $M_X(V)$.

[Proof](../SharedGK/MultiplicitySpaces/README.md#the-form-on-the-space-of-copies) · [`compact_signature_dimension`](../SharedGK/MultiplicitySpaces/MultiplicityDimension.lean#L24) · [`IsMultiplicityForm.isotypic_inertia`](../SharedGK/MultiplicitySpaces/MultiplicityIsotypic.lean#L51)

### 20. The two inequalities of equation (1)

Under the hypotheses of entry 18 put $\xi=\mu-\nu$. One can choose the
subquotient before choosing $h$. For each $h$ there is one nondegenerate
invariant Hermitian form $b$ on $Z$ such that the following holds.
Let $U$ be an occurring Levi type of highest weight $\xi+\Delta$ with
$\mu+\Delta$ dominant for $K$. A type $V$ of highest weight $\mu+\Delta$
occurs in $X$. For every such $V$, writing $\operatorname{in}$ for the
positive and negative indices in that order, one has componentwise
$$
\operatorname{in}(b_U;M_Z(U))
\leq\operatorname{in}(h_V;M_I(V))
\leq\operatorname{in}(h_V;M_X(V)).
$$

[Proof of equation (1)](Proofs.md) · [`MultiplicityTransfer.indices`](../SharedGK/MultiplicitySpaces/MultiplicitySignatures.lean#L151) · [`theorem23_left_multiplicities`](../AlgebraicFPP.lean#L198) · [`theorem23_multiplicity_signature`](../AlgebraicFPP.lean#L214)

### 21. The full parabolic

Under the hypotheses of entry 10 for the full parabolic the two degree-zero
isomorphisms transport the isotypic spaces and the compact intertwiner
spaces. Pullback preserves both indices on each isotypic space and, for
every multiplicity form, on the space of copies.

[Proof](../SharedGK/FullParabolic/) · [`theorem23_identity`](../SharedGK/FullParabolic/FullSignatures.lean#L32) · [`theorem23_identity_multiplicities`](../SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L157)

[Knapp–Vogan cohomological induction](../CohomologicalInduction.md) · [Paper blueprint](../../FPP.md)
