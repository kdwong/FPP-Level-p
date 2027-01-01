---
id: classical_fpp.hermitian_dual_complexes
title: Exact Hermitian duality for algebraic pair complexes
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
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
  - artifact: proof-classicalfpp-hermitiangeneratorevaluation
    locator: ClassicalFPP.ProperThetaStableParabolic.equal_values_of_inducing_generators
  - artifact: proof-classicalfpp-hermitiangeneratorevaluation
    locator: ClassicalFPP.ProperThetaStableParabolic.ordinary_comparison_on_generators
  - artifact: proof-classicalfpp-hermitianmateevaluation
    locator: ClassicalFPP.ProperThetaStableParabolic.compact_square_of_mate_evaluations
  - artifact: proof-classicalfpp-hermitianrestrictiongenerators
    locator: ClassicalFPP.ProperThetaStableParabolic.comparison_of_compatible_generators
  - artifact: proof-classicalfpp-hermitianrestrictionsquare
    locator: ClassicalFPP.ProperThetaStableParabolic.comparison_of_compatible_restrictions
  - artifact: proof-classicalfpp-hermitianparabolicevaluation
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_evaluation
  - artifact: proof-classicalfpp-hermitianparabolicsquare
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie
  - artifact: proof-classicalfpp-hermitianrestrictioncomplex
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_complex
  - artifact: proof-classicalfpp-hermitianrestrictionhomology
    locator: ClassicalFPP.Representations.homology_of_restricted_dual_square
  - artifact: proof-classicalfpp-hermitianrestrictiononhomology
    locator: ClassicalFPP.Representations.DualRestrictionOnHomology
  - artifact: proof-classicalfpp-hermitianrestrictiononhomology
    locator: ClassicalFPP.Representations.dualRestrictionOnHomology_of_complex
  - artifact: proof-classicalfpp-hermitianhomologybycomponents
    locator: ClassicalFPP.Representations.dualRestrictionOnHomology_of_components
  - artifact: proof-classicalfpp-hermitianinductioncompactrestriction
    locator: ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_homology
  - artifact: proof-classicalfpp-dualcomplexcomparison
    locator: ClassicalFPP.HomologyComparison.dualComparisonOnComplex
  - artifact: proof-classicalfpp-dualcomplexcomparison
    locator: ClassicalFPP.HomologyComparison.dualRestrictionOnComplex
  - artifact: proof-classicalfpp-hermitianprojectioncomparison
    locator: ClassicalFPP.HomologyComparison.restrict_homology_comp
  - artifact: proof-classicalfpp-hermitianprojectioncomparison
    locator: ClassicalFPP.HomologyComparison.derivedComparison_of_homology
  - artifact: proof-classicalfpp-derivedrestrictionsquare
    locator: ClassicalFPP.HomologyComparison.derivedSquare_of_resolutions
  - artifact: proof-classicalfpp-hermitianresolutioncomponent
    locator: ClassicalFPP.PairHecke.derivedHermitianComparison_homology_formula
  - artifact: proof-classicalfpp-hermitianhomologyprojection
    locator: ClassicalFPP.Representations.DualRestrictionOnHomology.project
  - artifact: proof-classicalfpp-derivedhermitianrestriction
    locator: ClassicalFPP.PairHecke.derivedHermitianComparison_of_restriction
  - artifact: proof-classicalfpp-derivedhermitianbycomponents
    locator: ClassicalFPP.PairHecke.derivedHermitianComparison_of_components
  - artifact: proof-classicalfpp-cohomologicalhermitianliecomparison
    locator: ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionComparison_compactLie
  - artifact: proof-classicalfpp-inducedpairingrestriction
    locator: ClassicalFPP.HomologyComparison.induced_pairing_of_comparisons
  - artifact: proof-classicalfpp-inducedpairingrestriction
    locator: ClassicalFPP.HomologyComparison.induced_pairing_pullback_comp
  - artifact: proof-classicalfpp-derivedformcomparison
    locator: ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionFormMap_compactLie
  - artifact: proof-classicalfpp-cohomologicalformrestriction
    locator: ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionFormMap_bottomLayer
  - artifact: proof-classicalfpp-hermitianpairingevaluation
    locator: ClassicalFPP.Representations.restrictedHermitianFunctorEvaluation_pullback
  - artifact: proof-classicalfpp-hermitianpairingevaluation
    locator: ClassicalFPP.Representations.positive_on_image_of_pairing_pullback
  - artifact: proof-classicalfpp-bottomlayerpairingevaluation
    locator: ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionPairing_bottomLayer
  - artifact: proof-classicalfpp-bottomlayerpairingevaluation
    locator: ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionPairing_positive_on_bottomLayerImage
  - artifact: proof-classicalfpp-cohomologicalbottomlayerpairing
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_leftBottomLayer_pairing
lean:
  repository: fpp
  modules:
  - ClassicalFPP.DerivedHermitianByComponents
  - ClassicalFPP.BottomLayerPairingEvaluation
  - ClassicalFPP.HermitianPairingEvaluation
  - ClassicalFPP.HermitianHomologyByComponents
  - ClassicalFPP.CohomologicalBottomLayerPairing
  - ClassicalFPP.HermitianInductionCompactEvaluation
  - ClassicalFPP.InducedPairingRestriction
  - ClassicalFPP.DerivedFormComparison
  - ClassicalFPP.CohomologicalFormRestriction
  - ClassicalFPP.CohomologicalHermitianLieComparison
  - ClassicalFPP.DualComplexComparison
  - ClassicalFPP.HermitianProjectionComparison
  - ClassicalFPP.DerivedRestrictionSquare
  - ClassicalFPP.HermitianResolutionComponent
  - ClassicalFPP.HermitianHomologyProjection
  - ClassicalFPP.DerivedHermitianRestriction
  - ClassicalFPP.DualInductionComparison
  - ClassicalFPP.HermitianGeneratorEvaluation
  - ClassicalFPP.HermitianMateEvaluation
  - ClassicalFPP.HermitianRestrictionGenerators
  - ClassicalFPP.HermitianRestrictionSquare
  - ClassicalFPP.HermitianRestrictionHomology
  - ClassicalFPP.HermitianParabolicEvaluation
  - ClassicalFPP.HermitianParabolicSquare
  - ClassicalFPP.HermitianRestrictionComplex
  - ClassicalFPP.HermitianRestrictionOnHomology
  - ClassicalFPP.HermitianInductionCompactRestriction
  - ClassicalFPP.HomologyExactComparison
  - ClassicalFPP.CompactHomAveraging
  - ClassicalFPP.RestrictedDualExact
  - ClassicalFPP.PairHermitianDualExact
  - ClassicalFPP.PairHermitianTranspose
  - ClassicalFPP.PairHermitianDualHomology
  - ClassicalFPP.HermitianDualComplexNaturality
  - ClassicalFPP.HermitianDualSelfAdjunction
  - ClassicalFPP.PairHermitianDualResolution
  - ClassicalFPP.BernsteinHermitianDerivedComparison
  - ClassicalFPP.DerivedHermitianNaturality
  - ClassicalFPP.ConjugateCompactRestriction
  - ClassicalFPP.HermitianInductionComparison
  - ClassicalFPP.CompletedRestrictionDualIso
  - ClassicalFPP.CompactLieHermitianConjugation
  declarations:
  - ClassicalFPP.PairHecke.derivedHermitianComparison_of_components
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionPairing_bottomLayer
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionPairing_positive_on_bottomLayerImage
  - ClassicalFPP.Representations.restrictedHermitianFunctorEvaluation_pullback
  - ClassicalFPP.Representations.positive_on_image_of_pairing_pullback
  - ClassicalFPP.Representations.dualRestrictionOnHomology_of_components
  - ClassicalFPP.ProperThetaStableParabolic.exists_leftBottomLayer_pairing_of_compactComparison
  - ClassicalFPP.PairHecke.hermitianInductionComparison_compactHomEvaluation
  - ClassicalFPP.HomologyComparison.induced_pairing_of_comparisons
  - ClassicalFPP.HomologyComparison.induced_pairing_pullback_comp
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionFormMap_compactLie
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionFormMap_bottomLayer
  - ClassicalFPP.ProperThetaStableParabolic.exists_leftBottomLayer_pairing
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianAmbientRestriction
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianCompactRestriction
  - ClassicalFPP.HomologyComparison.dualComparisonOnComplex
  - ClassicalFPP.HomologyComparison.dualRestrictionOnComplex
  - ClassicalFPP.HomologyComparison.restrict_homology_comp
  - ClassicalFPP.HomologyComparison.derivedComparison_of_homology
  - ClassicalFPP.HomologyComparison.derivedSquare_of_resolutions
  - ClassicalFPP.PairHecke.derivedHermitianComparison_homology_formula
  - ClassicalFPP.Representations.DualRestrictionOnHomology.project
  - ClassicalFPP.PairHecke.derivedHermitianComparison_of_restriction
  - ClassicalFPP.ProperThetaStableParabolic.derivedHermitianInductionComparison_compactLie
  - ClassicalFPP.adjunction_square_of_mates
  - ClassicalFPP.ProperThetaStableParabolic.equal_values_of_inducing_generators
  - ClassicalFPP.ProperThetaStableParabolic.ordinary_comparison_on_generators
  - ClassicalFPP.ProperThetaStableParabolic.compact_square_of_mate_evaluations
  - ClassicalFPP.ProperThetaStableParabolic.comparison_of_compatible_generators
  - ClassicalFPP.ProperThetaStableParabolic.comparison_of_compatible_restrictions
  - ClassicalFPP.Representations.homology_of_restricted_dual_square
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionAmbientRestriction
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionCompactRestriction
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionAmbientRestrictionComplex
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionCompactRestrictionComplex
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_complex
  - ClassicalFPP.Representations.DualRestrictionOnHomology
  - ClassicalFPP.Representations.dualRestrictionOnHomology_of_complex
  - ClassicalFPP.ProperThetaStableParabolic.hermitianInductionComparison_compactLie_homology
  - ClassicalFPP.HomologyComparison.homology_restriction_paste
  - ClassicalFPP.PairHecke.hermitianInductionComparison_compactEvaluation_of_fixedCut
  - ClassicalFPP.CompactHecke.exists_colinear_generalized_inverse
  - ClassicalFPP.RationalComodule.restrictedDualTranspose_exact
  - ClassicalFPP.Representations.restrictedHermitianDualFunctor_evaluation
  - ClassicalFPP.Representations.restrictedHermitianDualFunctor_map_exact
  - ClassicalFPP.Representations.restrictedHermitianTransposeEquiv
  - ClassicalFPP.Representations.restrictedHermitianDual_homologyIso
  - ClassicalFPP.Representations.restrictedHermitianDual_homologyIso_naturality
  - ClassicalFPP.Representations.restrictedHermitianDual_injectiveResolution_ι_zero
  - ClassicalFPP.Representations.restrictedHermitianDual_injectiveResolution_restrict_ι_zero
  - ClassicalFPP.Representations.restrictedHermitianDual_homologyIso_restriction
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIsoCohomology
  - ClassicalFPP.Representations.restrictedHermitianDualAdjunction
  - ClassicalFPP.Representations.restrictedHermitianDual_injective_of_projective
  - ClassicalFPP.Representations.restrictedHermitianDual_injectiveResolution
  - ClassicalFPP.PairHecke.derivedHermitianComparison_of_natIso
  - ClassicalFPP.PairHecke.derivedHermitianComparison_naturality
  - ClassicalFPP.PairHecke.derivedHermitianComparisonNatIso_hom_app_resolution
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualNatIso
  - ClassicalFPP.PairHecke.bernsteinDerivedFormMap_pullback
  - ClassicalFPP.dualInductionComparison
  - ClassicalFPP.dualInductionComparison_transpose
  - ClassicalFPP.Representations.conjugateCompactRestrictionIso
  - ClassicalFPP.Representations.hermitianInductionComparison
  - ClassicalFPP.PairHecke.completedRestrictionDualIso
  - ClassicalFPP.PairHecke.hermitianInductionComparison_compactEvaluation
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIso
  - ClassicalFPP.CartanPair.compactLiePairConjugation
  - ClassicalFPP.ProperThetaStableParabolic.compactLieAtLeviGroupConjugation
  - ClassicalFPP.Representations.restrictedHermitianDual_restrictLieNatIso
  - ClassicalFPP.Representations.restrictedHermitianDual_restrictLieNatIso_evaluation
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

**Theorem.** Suppose the complex points of the coordinate Hopf algebra of an algebraic pair separate its elements, and suppose there is a left integral taking the value $1$ at the unit. For compatible real-form conjugations of the pair, rational Hermitian duality is an exact contravariant functor. Let $K_\bullet$ be a chain complex of algebraic pair modules. Then the Hermitian dual of $H_n(K_\bullet)$ identifies with the degree-$n$ cohomology of the complex obtained by applying Hermitian duality termwise and reversing the differentials. In particular, the Hermitian dual of the $n$-th left derived Bernstein module is computed by applying this procedure to the Bernstein images of any projective resolution. For any two algebraic pair modules $X$ and $Y$, the equivariant maps from $X$ to $Y^h$ and the equivariant maps from $Y$ to $X^h$ correspond naturally by conjugate transposition. A projective resolution of an algebraic pair module gives an injective resolution of its rational Hermitian dual by termwise dualization. For compatible real forms, conjugation commutes naturally with ordinary compact restriction. Hence an ordinary contragredient comparison for completed restriction and the Bernstein adjunction give the degree-zero Hermitian comparison. Given a natural comparison between Hermitian-dual Bernstein induction and Zuckerman induction of the dual in degree zero, the corresponding comparison holds in all derived degrees.

For an inclusion of Lie algebras compatible with the real-form conjugations and with the same compact group, restriction commutes naturally with the rational Hermitian dual. The natural isomorphism preserves evaluation. This applies both to restriction from the ambient pair to the compact Lie pair and to restriction with the compact Levi group.

**Proof.**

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

**Proposition.** Let $K$ be the ambient compact group and $M$ the compact Levi group. Assume the separation and normalized integral hypotheses above for both groups, and fix the direct sum decompositions of their coordinate coalgebras into finite-dimensional subcoalgebras. Denote Lie restriction to $\mathfrak k$ at fixed group $K$ and $M$ by $U$ and $V$, respectively. Write $D$ for restricted Hermitian duality in each category and $u:UD\to DU$, $v:VD\to DV$ for the preceding isomorphisms. For $n\geq 0$, let $B_n$ and $G_n$ be the $n$-th left derived Bernstein functor and the $n$-th right derived Zuckerman functor. A prime indicates their analogues for the smaller Lie algebra. Suppose $U$ and $V$ are exact, $V$ preserves projectives and injectives, and the two inclusions of pairs respect the conjugations and the compact restriction. Write $\alpha_n:UB_n\to B'_nV$ and $\beta_n:UG_n\to G'_nV$ for the canonical restriction isomorphisms. For every $(\mathfrak g,M)$-module $X$, the Hermitian comparison $\delta_{n,X}:DB_nX\to G_nDX$ satisfies
```math
G'_n(v_X)\circ\beta_{n,DX}\circ U(\delta_{n,X})
=\delta'_{n,VX}\circ D(\alpha_{n,X}^{-1})\circ u_{B_n X}.
```

**Proof.** First consider ordinary induction. Under the adjunction between compact restriction and Zuckerman induction it suffices to compare the transposes of the two composites. Let $e_T$ be the local identity associated with a finite set $T$ of summands in the compact coordinate coalgebra. For a functional $\eta$ in the restricted Hermitian dual of the Bernstein module, put $\eta'=D(\alpha_X^{-1})u_{\Pi X}(\eta)$, where $\Pi$ denotes ordinary Bernstein induction and $\alpha$ denotes its restriction isomorphism. By the evaluation formula below, for sufficiently large $T$ the two transposes have values $\eta([e_T\otimes x])$ and $\eta'([e_T\otimes x])$ on each $x\in X$, in the respective Bernstein modules. A single $T$ suffices by taking the union of the two finite sets. These values agree because $\alpha_X^{-1}$ identifies the generators and $u$ preserves evaluation. The morphism $v$ also preserves evaluation. Injectivity of the evaluation map and the adjunction prove the ordinary identity.

Apply this identity to each term of a projective resolution $J_\bullet$ of $X$. By exactness, $VJ_\bullet$ resolves $VX$ by projectives. The cochain map $v_{J_\bullet}$ compares the two injective resolutions and lifts $v_X$ by naturality at the augmentation. Exactness gives the corresponding square on homology. This square and naturality of the isomorphisms computing derived functors on these resolutions give the displayed formula. $\square$

**Proposition.** Let $\mathfrak q$ be the prescribed theta-stable parabolic, let $Z$ be an algebraic Levi module, and put $I=I_{\overline{\mathfrak q}}(Z\otimes\det\mathfrak u)$, the normalized opposite-induced coefficient. Let $U_Z\subseteq I|_{\mathfrak k}$ be the compactly generated coefficient defining the bottom-layer map, and put $S=\dim(\mathfrak u\cap\mathfrak k)$. Write $B_P=L_S\Pi_P$, $B_K=L_S\Pi_K$, $Z_P=R^S\Gamma_P$ and $Z_K=R^S\Gamma_K$ for the ambient and compact derived induction functors. Fix the same scalar identification of the compact relative determinant line in the two middle-degree comparisons.

There exist compatible comparisons $E_P:B_P\simeq Z_P$ and $E_K:B_K\simeq Z_K$ such that the following holds. Let $H$ be an invariant Hermitian form on $I$, and let $f_H:I\to I^h$ be its associated morphism to the rational Hermitian dual. Write $\delta_P:(B_PI)^h\simeq Z_P(I^h)$ for the canonical derived Hermitian comparison, and define
```math
\Phi_{P,H}=\delta_P^{-1}\circ Z_P(f_H)\circ E_P.
```
Define $\Phi_{K,H|U_Z}$ in the same way from the restricted Hermitian form. Let $m:B_KU_Z\to(B_PI)|_{\mathfrak k}$ be the derived compact inclusion followed by the inverse Bernstein restriction comparison. Under the evaluation-preserving identification of restricted Hermitian duals,
```math
\Phi_{K,H|U_Z}=m^h\circ(\Phi_{P,H}|_{\mathfrak k})\circ m.
```

**Proof.** The canonical derived Hermitian comparison commutes with compact Lie restriction. Naturality of the derived Zuckerman functor and compatibility of $E_P$ and $E_K$ therefore give equality of the induced morphisms after restriction. The coefficient Hermitian morphism on $U_Z$ is the pullback of $f_H$. Naturality of induced pairings gives the displayed identity. The middle-degree comparisons constructed from the same determinant identification satisfy the required compatibility. Uniqueness of the normalized algebraic integral identifies the integrals used in their two constructions. $\square$

**Scope.** The completed restriction of the rational contragredient is naturally isomorphic to the rational contragredient of ordinary restriction. The comparison respects the Lie algebra action and the compact coaction. The Bernstein adjunction gives the degree-zero comparison from this isomorphism. Consequently, in every degree the Hermitian dual of left derived Bernstein induction is naturally isomorphic to right derived Zuckerman induction of the Hermitian dual. [Knapp–Vogan, Theorem 0.44(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26)



**Proposition.** Retain the hypotheses of the algebraic Bernstein–Zuckerman comparison. Write $\Pi$ for Bernstein induction, $\Gamma$ for the Zuckerman functor, $D$ for the rational Hermitian dual, and $\eta_X:D(\Pi X)\to\Gamma(DX)$ for the underived comparison. For a pair morphism $F:T\to D(\Pi X)$, let
```math
g_F:\mathrm{Res}\,T\longrightarrow DX
```
be the image of $\eta_X\circ F$ under the adjunction between compact restriction and Zuckerman induction. Let $\mathcal R(K)$ denote the compact Hecke algebra of the Bernstein construction. For $a\in\mathcal R(K)$ and $t\in T$, put
```math
a^\dagger t
 =c_T^{-1}\!\left((\mathrm{id}\otimes S^\ast a)
        \delta_{\overline T}(c_Tt)\right).
```
Here $c_T:T\to\overline T$ is the canonical conjugate-linear identification, $\delta_{\overline T}$ is the compatible rational compact coaction on the conjugate module, and $S^\ast$ is the previously defined convolution antipode. Then, for every $x\in X$,
```math
\mathrm{ev}_X\bigl(g_F(a^\dagger t),x\bigr)
 =\mathrm{ev}_{\Pi X}\bigl(F(t),[a\otimes x]\bigr).
```
Here $[a\otimes x]$ denotes the class of $a\otimes x$ in the balanced tensor product defining $\Pi X$. The identity holds for arbitrary algebraic modules $T$ and $X$.

**Proof.** Transpose $F$ and $g_F$ by the Hermitian adjunction. The counit identity identifies their Bernstein adjoints through the completed restriction isomorphism. Evaluate these two maps on $a\otimes x$. The Bernstein adjunction gives the right-hand side, and the evaluation formula for completed Hermitian restriction gives the left-hand side. Applying the involutivity of Hermitian transposition proves the formula. $\square$

**Remark.** The formula for compact projections follows by taking $T=D(\Pi X)$, $F$ the identity, and $a$ a compact local identity. The application to the selected constituent is given in [Theorem 2.3](../../RepresentationTheory.ClassicalFPP/02_preliminaries/result_2_3.md).


**Theorem.** Put $S=\dim(\mathfrak u\cap\mathfrak k)$. Fix a scalar identification $\varepsilon$ of the dual determinant line of $\mathfrak k/(\mathfrak k\cap\mathfrak l)$. Let $E_0:B_K\to Z_K$ be a compact comparison in degree $S$ which induces the comparison prescribed by $\varepsilon$ on maps from every finite-dimensional compact module. There exists an ambient comparison $E:B_P\to Z_P$ such that, for every ambient coefficient module $Y$,
```math
c^\Gamma_Y\circ\mathrm{Res}(E_Y)
  =(E_0)_{\mathrm{Res}\,Y}\circ c^\Pi_Y.
```
Here $\mathrm{Res}$ denotes restriction to the compact Lie algebra, and $c^\Pi$ and $c^\Gamma$ denote the Bernstein and Zuckerman restriction isomorphisms. For every inducing module $Z$ and every invariant Hermitian form $H$ on the normalized opposite induction of $Z$, the same comparison $E$ satisfies
```math
F_{0,H}=m^\ast F_H.
```
The morphism $m$ is the bottom-layer map defined above. Write $F_H$ for the pairing induced by $E$ and $F_{0,H}$ for the pairing induced by $E_0$ from the restriction of $H$ to $U_Z$. The equality uses the canonical identification of restricted Hermitian duals. Neither positivity of $H$ nor invertibility of the parabolic comparison is required.

**Proof.** Choose the ambient comparison associated with $\varepsilon$. Uniqueness of the normalized left integral on the compact Levi group identifies the integrals in the two restriction maps. The restriction formula on compact coefficients gives the displayed commutative square. The pullback identity for the bottom layer then applies for each $Z$ and $H$. $\square$

The normalization on the inducing module and the signatures on the selected constituent are treated in [Theorem 2.3](../../RepresentationTheory.ClassicalFPP/02_preliminaries/result_2_3.md).
