---
id: classical_fpp.hermitian_dual_complexes
title: Exact Hermitian duality for algebraic pair complexes
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_hermitian_dual
- classical_fpp.rational_restricted_dual
- classical_fpp.abelian_pair_modules
- classical_fpp.left_cohomological_induction
- classical_fpp.completed_restriction
- classical_fpp.hecke_regular_completion
source:
  spans:
  - artifact: proof-classicalfpp-completedrestrictiondualiso
    locator: ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIso
  - artifact: proof-classicalfpp-hermitianinductioncompactrestriction
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_evaluation
  - artifact: proof-classicalfpp-hermitianinductioncompactrestriction
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie
  - artifact: proof-classicalfpp-hermitianinductioncompactrestriction
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_complex
  - artifact: proof-classicalfpp-hermitianinductioncompactrestriction
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_homology
  - artifact: proof-classicalfpp-cohomologicalhermitianliecomparison
    locator: ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionComparison_compactLie
  - artifact: proof-classicalfpp-cohomologicalbottomlayerpairing
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_leftBottomLayer_pairing
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHomAveraging
  - ClassicalFPP.RestrictedDualExact
  - ClassicalFPP.PairHermitianDualExact
  - ClassicalFPP.PairHermitianTranspose
  - ClassicalFPP.PairHermitianDualHomology
  - ClassicalFPP.HermitianDualComplexNaturality
  - ClassicalFPP.HomologyExactComparison
  - ClassicalFPP.DerivedHermitianNaturality
  - ClassicalFPP.HermitianDualSelfAdjunction
  - ClassicalFPP.PairHermitianDualResolution
  - ClassicalFPP.BernsteinHermitianDerivedComparison
  - ClassicalFPP.DualInductionComparison
  - ClassicalFPP.ConjugateCompactRestriction
  - ClassicalFPP.HermitianInductionComparison
  - ClassicalFPP.CompletedRestrictionDualIso
  - ClassicalFPP.HermitianInductionCompactEvaluation
  - ClassicalFPP.HermitianInductionCompactRestriction
  - ClassicalFPP.CohomologicalHermitianLieComparison
  - ClassicalFPP.CohomologicalBottomLayerPairing
  - ClassicalFPP.CompactLieHermitianConjugation
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.exists_leftBottomLayer_pairing_of_compactComparison
  - ClassicalFPP.PairHecke.hermitianInductionComparison_compactHomEvaluation
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionFormMap_compactLie
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionFormMap_bottomLayer
  - ClassicalFPP.ProperThetaStableParabolic.exists_leftBottomLayer_pairing
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianAmbientRestriction
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianCompactRestriction
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionComparison_compactLie
  - ClassicalFPP.adjunction_square_of_mates
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionAmbientRestriction
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionCompactRestriction
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionAmbientRestrictionComplex
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionCompactRestrictionComplex
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_complex
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_homology
  - ClassicalFPP.HomologyComparison.homology_restriction_paste
  - ClassicalFPP.PairHecke.hermitianInductionComparison_compactEvaluation_of_fixedCut
  - ClassicalFPP.CompactHecke.exists_colinear_generalized_inverse
  - ClassicalFPP.RationalComodule.restrictedDualTranspose_exact
  - ClassicalFPP.PairModule.restrictedHermitianDualFunctor_evaluation
  - ClassicalFPP.PairModule.restrictedHermitianDualFunctor_map_exact
  - ClassicalFPP.PairModule.restrictedHermitianTransposeEquiv
  - ClassicalFPP.PairModule.restrictedHermitianDual_homologyIso
  - ClassicalFPP.PairModule.restrictedHermitianDual_homologyIso_naturality
  - ClassicalFPP.PairModule.restrictedHermitianDual_injectiveResolution_ι_zero
  - ClassicalFPP.PairModule.restrictedHermitianDual_injectiveResolution_restrict_ι_zero
  - ClassicalFPP.PairModule.restrictedHermitianDual_homologyIso_restriction
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIsoCohomology
  - ClassicalFPP.PairModule.restrictedHermitianDualAdjunction
  - ClassicalFPP.PairModule.restrictedHermitianDual_injective_of_projective
  - ClassicalFPP.PairModule.restrictedHermitianDual_injectiveResolution
  - ClassicalFPP.PairHecke.derivedHermitianComparison_of_natIso
  - ClassicalFPP.PairHecke.derivedHermitianComparison_naturality
  - ClassicalFPP.PairHecke.derivedHermitianComparisonNatIso_hom_app_resolution
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualNatIso
  - ClassicalFPP.PairHecke.bernsteinDerivedFormMap_pullback
  - ClassicalFPP.dualInductionComparison
  - ClassicalFPP.dualInductionComparison_transpose
  - ClassicalFPP.PairModule.conjugateCompactRestrictionIso
  - ClassicalFPP.PairModule.hermitianInductionComparison
  - ClassicalFPP.PairHecke.completedRestrictionDualIso
  - ClassicalFPP.PairHecke.hermitianInductionComparison_compactEvaluation
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIso
  - ClassicalFPP.CartanPair.compactLiePairConjugation
  - ClassicalFPP.ProperThetaStableParabolic.compactLieAtLeviGroupConjugation
  - ClassicalFPP.PairModule.restrictedHermitianDual_restrictLieNatIso
  - ClassicalFPP.PairModule.restrictedHermitianDual_restrictLieNatIso_evaluation
  - ClassicalFPP.HomologyComparison.mapHomologyIso_op_hom
  - ClassicalFPP.HomologyComparison.dual_homology_restriction
  - ClassicalFPP.HomologyComparison.dual_comparison_transport
  - ClassicalFPP.HomologyComparison.induced_pairing_transport
  - ClassicalFPP.HomologyComparison.restricted_pairing_pullback_iso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exact Hermitian duality for algebraic pair complexes

**Statement.** Suppose the complex points of the coordinate Hopf algebra of an algebraic pair separate its elements, and suppose there is a left integral taking the value $1$ at the unit. For compatible real-form conjugations of the pair, rational Hermitian duality is an exact contravariant functor. Let $K_\bullet$ be a chain complex of algebraic pair modules. Then the Hermitian dual of $H_n(K_\bullet)$ identifies with the degree-$n$ cohomology of the complex obtained by applying Hermitian duality termwise and reversing the differentials. In particular, the Hermitian dual of the $n$-th left derived Bernstein module is computed by applying this procedure to the Bernstein images of any projective resolution. For any two algebraic pair modules $X$ and $Y$, the equivariant maps from $X$ to $Y^h$ and the equivariant maps from $Y$ to $X^h$ correspond naturally by conjugate transposition. A projective resolution of an algebraic pair module gives an injective resolution of its rational Hermitian dual by termwise dualization. For compatible real forms, conjugation commutes naturally with ordinary compact restriction. Hence an ordinary contragredient comparison for completed restriction and the Bernstein adjunction give the degree-zero Hermitian comparison. Given a natural comparison between Hermitian-dual Bernstein induction and Zuckerman induction of the dual in degree zero, the corresponding comparison holds in all derived degrees.

For an inclusion of Lie algebras compatible with the real-form conjugations and with the same compact group, restriction commutes naturally with the rational Hermitian dual. The natural isomorphism preserves evaluation. This applies both to restriction from the ambient pair to the compact Lie pair and to restriction with the compact Levi group.

**Proof plan.**

1. An equivariant map of comodules admits a colinear generalized inverse by averaging a linear generalized inverse. Here a generalized inverse of $g$ is a map $s$ with $gsg=g$. If a rational functional on the middle term of an exact sequence annihilates the preceding image, the functional is its composite with $sg$, since $v-sg(v)$ belongs to that image for every $v$. Precomposition with the colinear $s$ is rational, which proves exactness of the restricted transpose sequence.
2. Conjugating the vector-space and coordinate actions preserves exact sequences. Composing conjugation with restricted duality gives exactness of the Hermitian dual functor. Applied to the opposite of a chain complex, this exact functor identifies dual homology with the cohomology of the termwise Hermitian dual complex. Apply the identification to the projective-resolution computation of the Bernstein derived functors.
3. An equivariant map $f$ to $Y^h$ gives the transposed functional by $f^t(y)(x)=\overline{f(x)(y)}$. Invariance yields a pair homomorphism into the rational dual by its lifting property. Injectivity of evaluation and involutivity of complex conjugation prove that transposition is an involution. Evaluating precomposition on both sides proves naturality and gives the adjunction.
4. Exactness makes the left adjoint of the Hermitian dual functor preserve monomorphisms, so the functor takes a projective object, viewed in the opposite category, to an injective object. Exactness at the augmentation and at the remaining terms gives the dual injective resolution.
5. Applying the degree-zero comparison to the terms and differentials identifies the dual Bernstein complex with the Zuckerman image of this injective resolution. Taking cohomology yields the derived comparison.
6. Compatibility of the coordinate conjugations and the Lie algebra conjugations makes the identity on the conjugate vector space an isomorphism after ordinary compact restriction. This isomorphism is natural and converts an ordinary contragredient comparison into a Hermitian comparison for completed restriction. Given the Bernstein adjunction, uniqueness of right adjoints then gives the degree-zero comparison.
7. Restriction to a smaller Lie algebra retains the compact coaction and the space of rational functionals. The identity on this space intertwines the two restricted Lie actions by compatibility of conjugation with the Lie inclusion. Naturality follows from evaluation of the contragredient of a morphism by precomposition. Real conjugation restricts to the compact Lie algebra because it is the complexification of a real Lie subalgebra. $\square$

**Naturality and transposition.** The homology identification commutes with the morphisms induced by every chain map. Indeed, the homology isomorphism for opposite complexes and the homology isomorphism for an exact functor are both natural. The augmentation in degree zero of the dual injective resolution is the Hermitian dual of the original augmentation. Under the adjunctions for compact restriction and Hermitian transposition, the degree-zero induction comparison is the Bernstein transpose followed by the comparison of restricted duals. This follows from the counit identity for the isomorphism of right adjoints and the reversal of arrows in the opposite category.

The derived comparison is natural with respect to every coefficient morphism. Lift the morphism to a map of projective resolutions and apply Bernstein induction and termwise Hermitian duality. Naturality of the projective-resolution computation, of exact Hermitian duality on homology, of the degree-zero comparison, and of the dual injective-resolution computation gives the derived naturality square. Consequently, for any chosen natural comparison between the two derived induction functors, inducing a pullback of a coefficient pairing gives the pullback of the induced morphism to the Hermitian dual.

Taking the coefficient morphism to be the identity identifies the canonical derived comparison with the comparison computed on any projective resolution. At the level of short complexes, the exact homology comparison commutes with passage to opposite categories. To see this, use right homology data before passage to the opposite category and the corresponding left homology data afterwards. Together with composition of exact homology comparisons and naturality, this proves that a natural comparison between exact duality functors and exact restriction induces the corresponding comparison on homology.

For algebraic pair complexes this gives the restriction identity for the canonical rational Hermitian-dual homology isomorphism. If the exact restriction preserves projective and injective objects, the termwise comparison between the two dual injective resolutions also respects the coaugmentation. This follows by applying naturality to the degree-zero augmentation of the projective resolution. The homology square passes through the resolution isomorphisms by composing with those isomorphisms and their inverses. For pairings expressed as morphisms to the Hermitian dual, commutation of the three constituent morphisms gives commutation of the induced pairing with restriction.

The same transported pairing can be pulled back along the original morphism or along its composite with a change of realization by an isomorphism. Naturality of dual restriction and cancellation of the isomorphism with its inverse give the equality of the two pullbacks.

The composition of the coefficient, restriction and duality squares on homology is verified separately as an identity of morphisms in an arbitrary category. It applies after the corresponding squares for the actual coefficient complexes have been proved.

The ordinary Hermitian induction comparisons now have verified equality of evaluations under compact Lie restriction. Let $B_P$ be ambient Bernstein induction and let $B_K$ be Bernstein induction at the compact Lie algebra. Superscript $h$ denotes the rational Hermitian dual. For a coefficient $X$, let $g_P$ and $g_K$ be the morphisms obtained from the two Hermitian induction comparisons by the respective Zuckerman adjunctions. Let $F_X:(B_PX)^h|_{\mathfrak k}\to(B_K(X|_{\mathfrak k}))^h$ be the composite of the evaluation-preserving dual restriction isomorphism and the Hermitian dual of the inverse Bernstein restriction isomorphism. The verified identity is $g_P(\xi)(x)=g_K(F_X\xi)(x)$ for every dual vector $\xi$ and every $x\in X$. The proof chooses a common compact local identity fixing the two conjugate dual vectors, applies the compact generator evaluation theorem, and uses the existing restriction and contragredient evaluation identities. The complete ordinary morphisms are now also proved equal: the Zuckerman adjunctions reduce their equality to the displayed evaluation identity, and injectivity of rational Hermitian evaluation gives equality of the adjunction images. This proves commutation of the ordinary Hermitian comparison with compact Lie restriction for every coefficient, without irreducibility, a range condition, or invertibility of the normalized parabolic comparison. The equality also holds for the corresponding canonical cochain maps for every coefficient chain complex, by applying the ordinary square in every degree. The corresponding homology square is also verified: naturality of exact restriction on homology, the cochain equality, and the restriction and naturality identities for the Hermitian-dual homology isomorphism give the result by the categorical pasting identity. Compatibility with the canonical derived-functor resolution isomorphisms is now also verified. The resulting derived Hermitian comparison commutes with compact Lie restriction in every degree: apply the homology square to a projective resolution, identify its two restricted dual injective resolutions, and use the canonical resolution formulas for the left and right derived restriction comparisons. No range condition or invertibility of the normalized parabolic comparison is assumed. The induced pairing identity on the actual left bottom layer is also verified, as stated below.

**Proposition.** Let $\mathfrak q$ be the prescribed theta-stable parabolic, let $Z$ be an algebraic Levi module, and put $I=I_{\overline{\mathfrak q}}(Z\otimes\det\mathfrak u)$, the normalized opposite-induced coefficient. Let $U_Z\subseteq I|_{\mathfrak k}$ be the compactly generated coefficient defining the bottom-layer map, and put $S=\dim(\mathfrak u\cap\mathfrak k)$. Write $B_P=L_S\Pi_P$, $B_K=L_S\Pi_K$, $Z_P=R^S\Gamma_P$ and $Z_K=R^S\Gamma_K$ for the ambient and compact derived induction functors. Fix the same scalar identification of the compact relative determinant line in the two middle-degree comparisons.

There exist compatible comparisons $E_P:B_P\simeq Z_P$ and $E_K:B_K\simeq Z_K$ such that the following holds. Let $H$ be an invariant Hermitian form on $I$, and let $f_H:I\to I^h$ be its associated morphism to the rational Hermitian dual. Write $\delta_P:(B_PI)^h\simeq Z_P(I^h)$ for the canonical derived Hermitian comparison, and define
$$
\Phi_{P,H}=\delta_P^{-1}\circ Z_P(f_H)\circ E_P.
$$
Define $\Phi_{K,H|U_Z}$ in the same way from the restricted Hermitian form. Let $m:B_KU_Z\to(B_PI)|_{\mathfrak k}$ be the derived compact inclusion followed by the inverse Bernstein restriction comparison. Under the evaluation-preserving identification of restricted Hermitian duals,
$$
\Phi_{K,H|U_Z}=m^h\circ(\Phi_{P,H}|_{\mathfrak k})\circ m.
$$

**Proof.** The canonical derived Hermitian comparison commutes with compact Lie restriction. Naturality of the derived Zuckerman functor and compatibility of $E_P$ and $E_K$ therefore give equality of the induced morphisms after restriction. The coefficient Hermitian morphism on $U_Z$ is the pullback of $f_H$. Naturality of induced pairings gives the displayed identity. The middle-degree comparisons constructed from the same determinant identification satisfy the required compatibility; uniqueness of the normalized algebraic integral identifies the integrals used in their two constructions. $\square$

**Scope.** The completed restriction of the rational contragredient is naturally isomorphic to the rational contragredient of ordinary restriction. The comparison respects the Lie algebra action and the compact coaction. The Bernstein adjunction gives the degree-zero comparison from this isomorphism. Consequently, in every degree the Hermitian dual of left derived Bernstein induction is naturally isomorphic to right derived Zuckerman induction of the Hermitian dual. [Knapp–Vogan, Theorem 0.44(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26)



**Proposition.** Retain the hypotheses and actual functors of the constructed algebraic Bernstein--Zuckerman comparison. Write $\Pi$ for Bernstein induction, $\Gamma$ for the Zuckerman functor, $D$ for the rational Hermitian dual, and $\eta_X:D(\Pi X)\to\Gamma(DX)$ for the actual underived comparison. For a pair morphism $F:T\to D(\Pi X)$, let
$$
g_F:\operatorname{Res}T\longrightarrow DX
$$
be the image of $F\eta_X$ under the actual restriction--Zuckerman adjunction. Let $\mathcal R(K)$ denote the compact Hecke algebra already used in the Bernstein construction. For $a\in\mathcal R(K)$ and $t\in T$, put
$$
a^\dagger t
 =c_T^{-1}\!\left((\operatorname{id}\otimes S^\ast a)
        \delta_{\overline T}(c_Tt)\right).
$$
Here $c_T:T\to\overline T$ is the canonical conjugate-linear identification, $\delta_{\overline T}$ is the compatible rational compact coaction on the conjugate module, and $S^\ast$ is the previously defined convolution antipode. Then, for every $x\in X$,
$$
\operatorname{ev}_X\bigl(g_F(a^\dagger t),x\bigr)
 =\operatorname{ev}_{\Pi X}\bigl(F(t),[a\otimes x]\bigr).
$$
The class $[a\otimes x]$ is the image of the compact Hecke tensor under the actual Bernstein balanced-tensor quotient. No finite-dimensionality assumption on $T$ or $X$, and no projection threshold, is required.

**Proof.** Transpose $F$ and $g_F$ using the established Hermitian dual adjunctions. The existing comparison-of-mates identity identifies their actual Bernstein adjoint morphisms through the completed restriction comparison. Apply the already proved Bernstein adjunction evaluation on the compact Hecke generator and the completed Hermitian restriction evaluation. The two Hermitian transposes give the displayed equality. $\square$

The former compact-projection formula is now a specialization of this one proof, with $T=D(\Pi X)$, $F$ the identity and $a$ a compact local identity. Its signature and the fixed-projection corollary are unchanged. The new general declaration and the two existing declarations have been examined after import, using only propositional extensionality, classical choice and quotient soundness. The derived formula for arbitrary finite sums of compact generators is established in the Bernstein--Shapiro evaluation results; the normalized inducing-form identity and selected-constituent comparison remain required. This proposition does not yet prove the normalized inducing-form identity, the selected-constituent signatures or External Theorem 2.3.


**Theorem.** Fix a determinant coordinate $\varepsilon$ and a compact middle comparison $E_0$ with the prescribed finite-compact-Hom characterization. There exists one ambient middle comparison $E$ such that the canonical derived restriction square commutes for every ambient coefficient module $Y$:
$$
c^\Gamma_Y\circ\operatorname{Res}(E_Y)
  =(E_0)_{\operatorname{Res}Y}\circ c^\Pi_Y.
$$
Here $c^\Pi$ and $c^\Gamma$ are the actual previously constructed Bernstein and Zuckerman derived restriction isomorphisms. The same $E$ gives the actual bottom-layer pullback identity for every inducing module $Z$ and every invariant Hermitian form $H$ on normalized opposite induction:
$$
F_{0,H}=m^\ast F_H.
$$
The morphism $m$ is the established derived inclusion of the actual compact submodule defining the left bottom layer; $F_H$ is the actual ambient derived coefficient-form morphism and $F_{0,H}$ the corresponding compact morphism, transported through the canonical Hermitian-dual restriction isomorphism. The comparisons are chosen before $Z$ and $H$. No positivity or global invertibility of the parabolic comparison is assumed.

**Proof.** Choose the constructed ambient middle comparison using $\varepsilon$. Normalize the compact Levi integral by the established algebraic uniqueness of a normalized left integral. The proved compact-coefficient restriction theorem gives the displayed square for every coefficient module. Apply the existing bottom-layer pullback identity to this same square for each $Z$ and $H$. $\square$

The principal source and imported declaration have been verified with only propositional extensionality, classical choice and quotient soundness. The calculation must still be identified with the normalized inducing form and passed to the image of the actual right bottom-layer map in the selected irreducible constituent.
