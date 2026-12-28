---
id: classical_fpp.zuckerman_compact_multiplicities
title: Compact multiplicities of the derived Zuckerman functors
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.zuckerman_derived_hom
- classical_fpp.compact_rational_splitting
- classical_fpp.rational_compact_multiplicity
source:
  spans:
  - artifact: proof-classicalfpp-compactzuckermancomputation
    locator: line 140, ClassicalFPP.Representations.zuckermanCompactHomIsoProjective_naturality
  - artifact: proof-classicalfpp-projectiveinjectiveextcomparison
    locator: ClassicalFPP.exists_projective_cocycle_of_injective
  - artifact: proof-classicalfpp-zuckermancocyclerepresentatives
    locator: ClassicalFPP.Representations.exists_zuckermanDerivedHomIso_cocycle
  - artifact: proof-classicalfpp-resolutionext
    locator: ClassicalFPP.projectiveHomologyIsoExt_apply_cycle_zero
  - artifact: proof-classicalfpp-homextcocyclecomparison
    locator: ClassicalFPP.homExt_comparison_eq_iff_zero
  - artifact: proof-classicalfpp-zuckermanhomextcomparison
    locator: ClassicalFPP.Representations.exists_zuckermanCompactHomIsoProjective_zero
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ResolutionExt
  - ClassicalFPP.ExactFunctorExtRepresentatives
  - ClassicalFPP.MapComplexExtension
  - ClassicalFPP.ResolutionExtensionComparison
  - ClassicalFPP.ResolutionExtExactFunctor
  - ClassicalFPP.CompactZuckermanComputation
  - ClassicalFPP.ProjectiveInjectiveExtComparison
  - ClassicalFPP.ZuckermanCocycleRepresentatives
  - ClassicalFPP.HomExtCocycleComparison
  - ClassicalFPP.ZuckermanHomExtComparison
  declarations:
  - ClassicalFPP.Representations.exists_zuckermanCompactHomIsoProjective_zero
  - ClassicalFPP.Representations.exists_zuckermanCompactHomIsoProjective_homotopy
  - ClassicalFPP.Representations.exists_zuckermanCompactHomIsoProjective_cocycles
  - ClassicalFPP.homExt_comparison_eq_iff_zero
  - ClassicalFPP.homExt_comparison_eq_iff_homotopy_succ
  - ClassicalFPP.injectiveResolutionExtCocycle
  - ClassicalFPP.projectiveResolutionExtCocycle
  - ClassicalFPP.projectiveHomologyIsoExt_apply_cycle_zero
  - ClassicalFPP.injectiveHomologyIsoExt_apply_cycle_zero
  - ClassicalFPP.projectiveHomologyIsoExt_apply_cycle_succ
  - ClassicalFPP.injectiveHomologyIsoExt_apply_cycle_succ
  - ClassicalFPP.Representations.exists_zuckermanDerivedHomIso_cocycle
  - ClassicalFPP.Representations.zuckermanHomIso_hom_apply
  - ClassicalFPP.exists_projective_cocycle_of_injective
  - ClassicalFPP.projective_injective_ext_eq_iff_homotopy
  - ClassicalFPP.projective_injective_ext_eq_iff
  - ClassicalFPP.homotopy_of_derived_map_eq_of_isKProjective
  - ClassicalFPP.projectiveHomologyIsoExt
  - ClassicalFPP.injectiveHomologyIsoExt
  - ClassicalFPP.injectiveHomologyIsoExt_precomp
  - ClassicalFPP.projectiveHomologyIsoExt_precomp
  - ClassicalFPP.injectiveHomologyIsoExt_postcomp
  - ClassicalFPP.projectiveHomologyIsoExt_postcomp
  - ClassicalFPP.mapExtendIso
  - ClassicalFPP.mapInjectiveResolution_extension_coaugmentation
  - ClassicalFPP.mapProjectiveResolution_extension_augmentation
  - ClassicalFPP.ext_mapExactFunctor_injectiveMk
  - ClassicalFPP.ext_mapExactFunctor_projectiveMk
  - ClassicalFPP.extAdjunctionMap
  - ClassicalFPP.injectiveHomologyIsoExt_adjunction
  - ClassicalFPP.projectiveHomologyIsoExt_adjunction
  - ClassicalFPP.Representations.fullCompactHomEquiv
  - ClassicalFPP.Representations.projective_of_full_compact
  - ClassicalFPP.Representations.zuckermanCompactHomIsoExt
  - ClassicalFPP.Representations.zuckermanCompactHomIsoProjective
  - ClassicalFPP.Representations.zuckermanCompactHomIsoProjective_precomp
  - ClassicalFPP.Representations.zuckermanCompactHomIsoProjective_naturality
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact multiplicities of the derived Zuckerman functors

**Statement.** Let $K$ be a linearly reductive algebraic group whose differentiated action in a pair $(\mathfrak k,K)$ has image all of $\mathfrak k$. Let $\Gamma$ be the right adjoint to restriction $\operatorname{Res}$ along a compatible homomorphism of pairs $(\mathfrak k,H)\to(\mathfrak k,K)$ that fixes $\mathfrak k$. For a finite-dimensional $(\mathfrak k,K)$-module $T$, a $(\mathfrak k,H)$-module $V$, and every $n\ge 0$, there is a linear isomorphism
$$
\operatorname{Hom}_K\!\left(T,R^n\Gamma(V)\right)
\cong \operatorname{Ext}^n_{(\mathfrak k,H)}\!\left(\operatorname{Res}T,V\right).
$$
If $J_\bullet\to\operatorname{Res}T$ is a projective resolution, this space is the cohomology in degree $n$ of $\operatorname{Hom}_{(\mathfrak k,H)}(J_\bullet,V)$.

**Proof plan.**

1. Rational $K$-intertwining implies $\mathfrak k$-intertwining by differentiation. Linear reductivity gives the lifting property for a finite-dimensional $T$, so $T$ is projective.
2. Apply equivariant Hom from $T$ to the right derived Zuckerman functor. The adjunction identifies the resulting complex with equivariant Hom from $\operatorname{Res}T$ into an injective resolution of $V$.
3. For each resolution and each positive degree, the map from cocycles to Ext is linear and surjective, with kernel the coboundaries. In degree zero the augmentation gives the usual identification with equivariant Hom. Both resolutions therefore compute the same Ext groups. For each morphism $a$ of source objects, the maps on both calculations agree with composition by the class of $a$ in degree zero. On the projective side the precomposition map is induced by any lift that commutes with the augmentations. In positive degrees the equality is checked on cocycle representatives. In degree zero it is the compatibility of the augmentation with composition. Composing these identities with the naturality of the Zuckerman calculation by an injective resolution proves compatibility with precomposition for the calculation by a projective resolution. $\square$

**Scope.** The comparison is at fixed compact Lie algebra. The [standard relative cochain computation](relative_pair_coefficients.md) identifies the Hom complex for the tensored standard resolution. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)

**Proposition.** Let $F\dashv G$ be an adjunction between linear abelian categories, with unit $\eta$. Assume that $F$ is exact and preserves projective objects, and that $G$ is linear and exact and preserves injective and projective objects. For every source object $A$, target object $Y$, and degree $n\geq 0$, the transpositions on the projective and injective complexes both induce the morphism
$$
\operatorname{Ext}^n(F A,Y)\longrightarrow\operatorname{Ext}^n(A,G Y),
\qquad
\xi\longmapsto [\eta_A]\circ G_*(\xi).
$$
Here $G_*$ is the map on Ext induced by the exact functor $G$, and the displayed composition denotes precomposition with the degree-zero class of $\eta_A$.

**Proof.** An exact functor carries a cocycle representative to the image of its representing morphism. Indeed, extension by zero commutes with the functor, and the resulting comparison of resolutions respects the augmentation and coaugmentation. These identities identify the images of the two representatives in the derived category. For the injective computation, transpose each cochain by applying $G$ and precomposing with $\eta_A$. For the projective computation, the components of $\eta$ give a morphism from the projective resolution of $A$ to the resolution obtained by applying $GF$. Naturality of $\eta$ implies commutation with the augmentations. Precomposition on Ext is therefore precomposition with $[\eta_A]$ in both cases. In degree zero the same identity is the adjunction formula for Hom. $\square$

**Proposition.** Let $\mathcal A$ be an $R$-linear abelian category, let $X,Y\in\mathcal A$, and assume that the Ext groups under consideration exist. Let $P_\bullet\to X$ be a projective resolution and $Y\to I^\bullet$ an injective resolution. Extend $P_\bullet$ and $I^\bullet$ by zero to integer-indexed cochain complexes, denoted by $\widetilde P$ and $\widetilde I$, and write
$$
\pi:\widetilde P\to X[0],\qquad \iota:Y[0]\to\widetilde I
$$
for their augmentation and coaugmentation. Fix $n\geq0$. A projective cocycle determines a cochain map $a:\widetilde P\to Y[0][n]$, and an injective cocycle determines a cochain map $b:X[0]\to\widetilde I[n]$. Let $\xi_P(a),\xi_I(b)\in\operatorname{Ext}^n(X,Y)$ be their classes under the native projective and injective resolution identifications. Then
$$
\xi_P(a)=\xi_I(b)
\quad\Longleftrightarrow\quad
\iota[n]\circ a\simeq b\circ\pi,
$$
where $\simeq$ denotes cochain homotopy. For every injective cocycle $b$, a projective cocycle $a$ with this property exists.

The existing ordinary Hom--Ext isomorphisms have the same representative interpretation. In degree $n+1>0$, their values on the class of a closed morphism $f:P_{n+1}\to Y$, respectively $g:X\to I^{n+1}$, are the native projective, respectively injective, Ext classes of that morphism. Consequently equality of the two ordinary Hom--Ext images is equivalent to the displayed homotopy for their native extended cocycles. In degree zero, a projective cocycle $f$ factoring as $a\pi_0$ and an injective cocycle $g$ factoring as $\iota_0b$ have images $[a]$ and $[b]$ in $\operatorname{Ext}^0(X,Y)$. Equality of the two images is equivalent to $a=b$.

**Proof.** The augmentation and coaugmentation identify the projective and injective Ext classes with their represented morphisms in the derived category. Since both maps are quasi-isomorphisms, cancellation gives equality of the augmented representatives in that category. The extended projective resolution is K-projective. The existing comparison from homotopy classes out of a K-projective complex to derived morphisms is injective, so equality of the derived morphisms is equivalent to homotopy. Surjectivity of the native projective cocycle-class projection supplies a representative for the class of any injective cocycle, and the equivalence just proved gives the required homotopy. For the ordinary Hom--Ext isomorphisms, the canonical cycle and homology comparisons identify an abstract cycle class with its concrete kernel representative. The existing positive-degree formulas then give the native Ext constructor. In degree zero the existing augmentation formulas give the original morphism under the degree-zero Ext identification, which is injective. $\square$

**Proposition.** Let $\operatorname{Res}$ be compact restriction between compatible algebraic pairs with the same Lie algebra, and let $\Gamma$ be its right adjoint with counit $\epsilon$. Assume that the ambient compact group is linearly reductive and that its differentiated inclusion is surjective. Fix a finite-dimensional ambient compact module $T$, a coefficient module $V$, an injective resolution $V\to I^\bullet$, and a projective resolution $J_\bullet\to\operatorname{Res}T$. Denote the existing projective-resolution multiplicity isomorphism by
$$
\Psi_n:\operatorname{Hom}(T,R^n\Gamma V)
\xrightarrow{\sim}H^n\operatorname{Hom}(J_\bullet,V).
$$
Let $f:T\to R^n\Gamma V$. Suppose that an equivariant cocycle lift $\beta:T\to Z^n\Gamma(I^\bullet)$ represents the image of $f$ under the canonical injective-resolution isomorphism. There exist cocycles
$$
\alpha\in Z^n\operatorname{Hom}(\operatorname{Res}T,I^\bullet),\qquad
\theta\in Z^n\operatorname{Hom}(J_\bullet,V)
$$
such that
$$
\alpha_n=\epsilon_{I^n}\circ\operatorname{Res}(\iota_n\beta),\qquad
[\theta]=\Psi_n(f),
$$
and the existing projective and injective Hom--Ext isomorphisms carry $[\theta]$ and $[\alpha]$ to the same Ext class. Here $\iota_n$ denotes inclusion of cocycles into $\Gamma(I^n)$, and the counit is the actual adjunction counit.

For $n>0$, the native extended cocycles of $\theta_n$ and $\alpha_n$, composed with the augmentation and coaugmentation, are homotopic. For $n=0$, the representatives may be chosen so that one morphism $a:\operatorname{Res}T\to V$ satisfies
$$
\theta_0=a\circ\pi^J_0,\qquad
\alpha_0=\iota^I_0\circ a.
$$
These statements concern the actual isomorphism $\Psi_n$ and the prescribed cocycle lift $\beta$.

**Proof.** Full compact projectivity follows from the existing algebraic reductivity result. The canonical exact-functor cycle comparison and the Zuckerman Hom adjunction therefore construct a cocycle representing the actual derived Hom image of $f$. Termwise adjunction is restriction followed by the counit, giving the displayed formula for $\alpha_n$. Choose $\theta$ representing the actual class $\Psi_n(f)$ using surjectivity of the cycle-class projection. By definition, $\Psi_n$ is the derived Hom comparison followed by the injective Hom--Ext isomorphism and the inverse projective Hom--Ext isomorphism. Cancelling the latter comparison proves equality of the two Ext images. The preceding proposition gives the homotopy in positive degree. In degree zero, the kernel property of the injective coaugmentation and the cokernel property of the projective augmentation factor the two representatives through morphisms $\operatorname{Res}T\to V$. Their equality follows from the degree-zero Hom--Ext criterion. $\square$

The Hom--Ext representative compatibility in the actual compact multiplicity map is thus verified, including degree zero. Preservation of the Hermitian pairing through the relative tensor--Hom, determinant-contraction and Shapiro identifications remains unproved.
