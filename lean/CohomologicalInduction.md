# Knapp–Vogan cohomological induction

[Results and proofs](#results-and-proofs) · [Catalogue of formalized properties](CohomologicalInduction/README.md) · [Proofs by subject](SharedGK/README.md) · [Use in another project](#use-in-another-lean-project)

This library treats algebraic cohomological induction in the sense of Knapp and Vogan,
*Cohomological Induction and Unitary Representations* (1995). It uses
[ABPTV’s algebraic Harish–Chandra modules](https://github.com/kdwong/ABPTV/blob/main/lean/HarishChandra.md).
The [general theory](SharedGK.lean) can be built separately from the paper
with `lake build SharedGK` in the `lean` directory.

## Definitions

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair.
An object of [the category $\mathrm{GK}(H)$](vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Category.lean)
has a complex Lie action $\sigma$ and a rational action $\pi$ of the whole algebraic group $K$.
They satisfy
$$
\pi(k)\sigma(X)\pi(k)^{-1}=\sigma(\operatorname{Ad}(k)X),
\qquad d\pi(Y)=\sigma(\iota(Y)),
$$
where $\iota:\operatorname{Lie}(K)\hookrightarrow\mathfrak g$ is the embedding of the pair.
The [Harish–Chandra subcategory](vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Serre.lean)
consists of the modules finitely generated over $U(\mathfrak g)$ with finite multiplicity
for every irreducible rational $K$-type. Resolutions are taken in $\mathrm{GK}(H)$.

Let $J\to K$ be a compatible homomorphism of compact factors at fixed Lie algebra.
Let $\mathfrak q=\mathfrak l\ltimes\mathfrak u$ be a $J$-stable subalgebra
with equivariant Levi projection. For left induction also fix an opposed subalgebra
$\overline{\mathfrak q}$ with the same Levi factor. For a Levi module $Z$ put
$Z^\#=Z\otimes\det(\mathfrak u)$, where $\det(\mathfrak u)$ is its top exterior power.
Inflate this same twist along the two projections. Write $\Pi$ for Bernstein’s functor
and $\Gamma$ for Zuckerman’s functor. For $n\geq 0$ the normalized functors are
$$
\begin{aligned}
\mathcal L_{\mathfrak q,n}(Z)
  &= L_n\Pi\left(U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z^\#\right),\\
\mathcal R^n_{\mathfrak q}(Z)
  &= R^n\Gamma\left(\operatorname{Coind}_{\mathfrak q}^{\mathfrak g}(Z^\#)_{\mathrm{rat}}\right).
\end{aligned}
$$
The subscript denotes the rational part for $J$.
The [precise data](CohomologicalInduction/README.md#definitions) include the two stability conditions
and the relations between the projections.

## Results and proofs

Each subject links to its proof folder. The declaration links open the corresponding
Lean statements and proofs. The [catalogue](CohomologicalInduction/README.md)
gives the hypotheses and conclusions, including the restrictions on the range of induction.
The [subject index](SharedGK/README.md) lists all 359 public lemmas and theorems
in the 17 folders. The tables below also link to supporting results in
[the parabolic theory](ClassicalFPP) and [the application to Theorem 2.3](AlgebraicFPP).

### Algebraic pairs

| Subject | Result | Principal Lean declarations |
| --- | --- | --- |
| [Modules and morphisms](SharedGK/Modules/) | The two actions determine the morphisms, isomorphisms and Harish–Chandra condition. | [`nonempty_iso_iff`](SharedGK/Modules/Representations.lean#L64), [`isHC_iff`](SharedGK/Modules/Representations.lean#L34) |
| [Rational representations](SharedGK/RationalRepresentations/) | A rational action has a unique right coaction. There is also a criterion for extension from a compact real form. | [`rational_iff_unique_coaction`](SharedGK/RationalRepresentations/ComplexPoints.lean#L88), [`harishChandra_iff_unique_action`](SharedGK/RationalRepresentations/RealPoints.lean#L97) |
| [Admissibility and subquotients](SharedGK/Subquotients/) | Finite multiplicity extends to every finite-dimensional source and descends to subquotients. Simple such subquotients are Harish–Chandra modules. | [`finite_hom_finite_source`](SharedGK/Subquotients/FiniteSources.lean#L106), [`harishChandra_of_simple_subquotient`](SharedGK/Subquotients/Subquotients.lean#L41) |
| [Lie induction and coinduction](SharedGK/LieInduction/) | Lie restriction has both adjoints. Induction and restriction are exact, and restriction preserves injectives. | [`inductionAdjunction`](SharedGK/LieInduction/Lie.lean#L205), [`coinductionAdjunction`](SharedGK/LieInduction/Stable.lean#L90), [`restriction_preservesInjectives`](SharedGK/LieInduction/LieExact.lean#L105) |
| [Restriction of projectives](SharedGK/LieInduction/README.md#restriction-of-projectives) | With the compact subpair, separating points and a normalized left integral, coinduction is exact and restriction preserves projectives. | [`lieCoinduction_preservesEpimorphisms`](ClassicalFPP/LieRestrictionProjectivity.lean#L169), [`restrictLie_preservesProjectiveObjects`](ClassicalFPP/LieRestrictionProjectivity.lean#L268) |
| [Hecke algebras](SharedGK/HeckeAlgebras/) | Locally unital Hecke actions recover the joint actions and their intertwiners. | [`heckeAction_ofHeckeAction`](SharedGK/HeckeAlgebras/Hecke.lean#L94), [`heckeHomEquiv`](SharedGK/HeckeAlgebras/Hecke.lean#L62) |
| [Compact restriction](SharedGK/CompactFunctors/) | Ordinary restriction is left adjoint to $\Gamma$. The functor $\Pi$ is left adjoint to completed restriction. | [`zuckermanAdjunction`](SharedGK/CompactFunctors/CompactRestriction.lean#L73), [`bernsteinAdjunction`](SharedGK/CompactFunctors/BernsteinAdjunction.lean#L102) |
| [Resolutions](SharedGK/Resolutions/) | The ambient category has enough injectives and projectives. | [`instEnoughInjectives`](SharedGK/Resolutions/Injectives.lean#L67), [`instEnoughProjectives`](SharedGK/Resolutions/Projectives.lean#L82) |
| [Character twists](SharedGK/CharacterTwists/) | Twisting is an equivalence. Compatible twists commute with $R^n\Gamma$. | [`twistEquivalence`](SharedGK/CharacterTwists/DirectTwist.lean#L40), [`rightZuckermanTwistIso`](SharedGK/CharacterTwists/DirectTwist.lean#L106) |
| [Normalization](SharedGK/Normalization/) | The determinant contributes the trace to the infinitesimal action. Both inflations use the positive determinant. | [`normalizedInflation_lieAction`](SharedGK/Normalization/Opposed.lean#L35), [`oppositeInflation_lieAction`](SharedGK/Normalization/Opposed.lean#L63) |
| [Derived functors](SharedGK/DerivedFunctors/) | Both normalized functors are defined in every degree. Restriction to a common stable Lie subalgebra commutes with $R^n\Gamma$. | [`leftCohomologicalInduction`](SharedGK/DerivedFunctors/Derived.lean#L24), [`rightCohomologicalInduction`](SharedGK/DerivedFunctors/RightDerived.lean#L23), [`changeRightZuckerman`](SharedGK/DerivedFunctors/CompactBaseChange.lean#L80) |
| [Finiteness under compact change](SharedGK/DerivedFunctors/) | For compatible presentations with separating points and linearly reductive compact factors, $R^n\Gamma$ preserves finite compact multiplicities. | [`finite_zuckermanDerived_compactHom`](ClassicalFPP/DerivedZuckermanFiniteMultiplicity.lean#L98) |
| [Fixed compact group](SharedGK/FullParabolic/) | Positive degrees vanish for the identity compact map. For the full parabolic both degree-zero functors are naturally isomorphic to the identity. | [`leftInduction_succ`](SharedGK/FullParabolic/FixedCompactGroup.lean#L63), [`rightInduction_succ`](SharedGK/FullParabolic/FixedCompactGroup.lean#L59), [`leftInductionIso`](SharedGK/FullParabolic/FullLeft.lean#L36), [`inductionIso`](SharedGK/FullParabolic/FullParabolic.lean#L105) |

### Parabolic induction

For this table fix the [proper $\theta$-stable parabolic and compatible Cartan data](verification/README.md#the-proper-parabolic)
of the paper. Write $\mathfrak k=\operatorname{Lie}(K)$, $J=K\cap L$ for the compact
Levi group, $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$ and $\rho(\mathfrak u)$
for the half-sum of the nilradical roots. Let $\lambda$ denote the inducing
infinitesimal-character parameter. The weakly good range means that
$\operatorname{Re}\langle\lambda+\rho(\mathfrak u),\alpha^\vee\rangle\geq 0$
for every nilradical root $\alpha$. The good range means that all inequalities are strict.

| Subject | Result | Lean proof |
| --- | --- | --- |
| [The inducing pairs](SharedGK/ParabolicPairs/) | The compact Levi embeds in $K$. The two projections are opposed and the positive kernel is $\mathfrak u$. | [`compactMap_injective`](SharedGK/ParabolicPairs/CompactLevi.lean#L41), [`opposed`](SharedGK/ParabolicPairs/LeviProjections.lean#L49), [`positiveProjection_kernel`](SharedGK/ParabolicPairs/LeviProjections.lean#L62) |
| [Infinitesimal characters](SharedGK/Normalization/) | Right induction and its subquotients have the shifted character $\chi_{\lambda+\rho(\mathfrak u)}$ under the connectedness hypothesis. | [Shift of the character](ClassicalFPP/RightCohomologicalSubquotientCharacter.lean#L110) |
| [Compact multiplicities](SharedGK/DerivedFunctors/) | Spaces of compact intertwiners are computed by relative homology on the left and relative cohomology on the right. | [Left](ClassicalFPP/LeftCohomologicalRelativeMultiplicity.lean#L50), [right](ClassicalFPP/RightCohomologicalRelativeMultiplicity.lean#L79) |
| [Vanishing](SharedGK/DerivedFunctors/) | Left induction vanishes above $S$. Right induction vanishes above $2S$, and above $S$ for admissible coefficients with the stated real structure. | [Left](ClassicalFPP/LeftCohomologicalVanishing.lean#L35), [right](ClassicalFPP/RightCohomologicalVanishing.lean#L101), [finite multiplicities](ClassicalFPP/RightCohomologicalVanishing.lean#L175) |
| [Induction in stages](SharedGK/ParabolicPairs/) | For the nested parabolics determined by a dominant projected parameter, successive middle-degree right inductions agree with the single induction. | [`projectedRightInductionStagesIsoObj`](ClassicalFPP/NestedRelativeRightVanishing.lean#L233) |
| [Comparison in degree $S$](SharedGK/Comparison/) | The Bernstein–Zuckerman isomorphism for the compact change of group has the prescribed restriction to $\mathfrak k$. | [Natural isomorphism](ClassicalFPP/BernsteinZuckermanAmbientComparison.lean#L281), [`hasAmbientComparison`](SharedGK/Comparison/AmbientMiddle.lean#L33) |
| [Hermitian duality](SharedGK/HermitianForms/) | Restricted Hermitian duality carries left induction to right induction of the dual in each degree. The comparison respects compact restriction. | [Duality](ClassicalFPP/NormalizedCohomologicalHermitianDual.lean#L53), [restriction](ClassicalFPP/CohomologicalHermitianLieComparison.lean#L157) |
| [Weakly good range](SharedGK/Comparison/) | For simple inducing data the normalized ordinary opposite-induced module is irreducible. For simple Hermitian Harish–Chandra data, middle-degree right induction is Hermitian self-dual. | [Ordinary induction](ClassicalFPP/NormalizedOppositeIrreducibility.lean#L46), [self-duality](ClassicalFPP/GoodRangeCohomologicalHermitian.lean#L147) |

### Lowest types and signatures

In [Theorem 2.3](../paper/FPP_Classical.pdf#page=4) a lowest $K$-type determines the
parameter $a=\lambda_a(\mu)$, and the parabolic must contain $\mathfrak q_a$.
For a subquotient $M\xleftarrow{i}N\xrightarrow{p}X$ and compact map $b$
the bottom-layer image in $X$ is $I=p(i^{-1}(\operatorname{im} b))$.

| Subject | Result | Lean proof |
| --- | --- | --- |
| [The two bottom layers](SharedGK/BottomLayer/) | The selected right subquotient admits a left realization with exactly the same subspace $I$ of $X$. | [`prescribed_pullback`](SharedGK/BottomLayer/PrescribedPullback.lean#L30), [`exists_left_image`](SharedGK/BottomLayer/LeftCorrespondence.lean#L45) |
| [Lowest types](SharedGK/LowestTypes/) | The inducing object and the constituent with the prescribed lowest type are unique up to isomorphism. Translation identifies the lowest types. | [`WeightIdentities`](SharedGK/LowestTypes/LeviWeights.lean#L50), [`theorem23_left`](AlgebraicFPP.lean#L107) |
| [Invariant forms](SharedGK/HermitianForms/) | Hermiticity is equivalent for the corresponding simple objects. One normalization of the Levi form works for all matched shifts. | [`SignatureInclusion.normalized`](SharedGK/HermitianForms/NormalizedForms.lean#L76), [`theorem23_left_signature`](AlgebraicFPP.lean#L164) |
| [Multiplicity forms](SharedGK/MultiplicitySpaces/) | The positive and negative indices are independent of the positive reference form. For a nondegenerate invariant form their sum is the compact multiplicity. | [`IsMultiplicityForm.inertia_eq`](SharedGK/MultiplicitySpaces/MultiplicityNormalization.lean#L44), [`compact_signature_dimension`](SharedGK/MultiplicitySpaces/MultiplicityDimension.lean#L24) |
| [Isotypic components](SharedGK/MultiplicitySpaces/) | The isotypic indices are the multiplicity indices multiplied by the dimension of the type, under the stated nondegeneracy hypothesis. | [`IsMultiplicityForm.isotypic_inertia`](SharedGK/MultiplicitySpaces/MultiplicityIsotypic.lean#L51) |
| [Equation (1)](SharedGK/MultiplicitySpaces/) | Both indices on the matched Levi multiplicity space are bounded by those on the copies in $I$, hence by those on all ambient copies. | [`theorem23_left_multiplicities`](AlgebraicFPP.lean#L198), [`theorem23_multiplicity_signature`](AlgebraicFPP.lean#L214) |
| [Full parabolic](SharedGK/FullParabolic/) | The degree-zero identifications preserve both indices on each isotypic space and on each space of copies. | [`theorem23_identity`](SharedGK/FullParabolic/FullSignatures.lean#L32), [`theorem23_identity_multiplicities`](SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L157) |

**Scope.** The [proof of Theorem 2.3](CohomologicalInduction/Proofs.md) concerns a
selected simple subquotient. The later [good-range application](AlgebraicFPP/HCSectionThree.lean)
takes irreducibility of the entire derived module as a separate hypothesis.
The [verification record](verification/README.md#verification) gives the precise scope of the Lean checks.

## Imports

```lean
import SharedGK
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.RealCoveringGroups.HarishChandraPair

#check GK.injectiveResolution
#check GK.projectiveResolution
#check Stable.inductionAdjunction
#check Stable.coinductionAdjunction
#check CompactMap.bernsteinAdjunction
#check CompactMap.zuckermanAdjunction
#check CompactMap.leftCohomologicalInduction
#check CompactMap.rightCohomologicalInduction
```

## Use in another Lean project

The [separate Lake package](CohomologicalInduction/lakefile.toml) reads the same sources as the paper. In a Lean 4.33.0 project, include the following entry in `lakefile.toml`.

```toml
[[require]]
name = "cohomologicalInduction"
git = "https://github.com/kdwong/FPP-Level-p.git"
rev = "main"
subDir = "lean/CohomologicalInduction"
```

Use `import SharedGK` for the general theory. The [manifest](CohomologicalInduction/lake-manifest.json) specifies the dependencies. The [ABPTV sources](vendor/ABPTV/SOURCES.json) supplying the category are included in the repository. The compact action and the Lie action are those of the original module throughout.

## Particular imports

The [subject index](SharedGK/README.md) gives the folder and file for each proof.
For example, `import SharedGK.DerivedFunctors.CompactBaseChange` gives the
change-of-group isomorphisms and `import SharedGK.BottomLayer.LeftCorrespondence`
gives the comparison of the two images. Use `import AlgebraicFPP` for Theorem 2.3.

[Paper blueprint](../FPP.md) · [Catalogue](CohomologicalInduction/README.md) · [Proof of the signature inequalities](CohomologicalInduction/Proofs.md)
