---
id: classical_fpp.lie_restriction_induction
title: Enveloping adjunctions at fixed compact group
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_induced_projectivity
- classical_fpp.rational_right_adjoints
- classical_fpp.relative_pbw_balancing
- classical_fpp.compact_rational_splitting
- classical_fpp.compact_restriction_zuckerman
- classical_fpp.zuckerman_tensor_projection
- classical_fpp.pair_tensor_exactness
- classical_fpp.relative_enveloping_exactness
source:
  spans:
  - artifact: proof-classicalfpp-zuckermanlierestrictionadjoint
    locator: line 68, ClassicalFPP.RationalInduction.zuckermanDerivedLieRestriction_adjoint
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LieRestrictionInduction
  - ClassicalFPP.LieRestrictionTensor
  - ClassicalFPP.LieRestrictionTensorEvaluation
  - ClassicalFPP.RationalInductionTensor
  - ClassicalFPP.RationalInductionTensorRelation
  - ClassicalFPP.LieRestrictionCoinduction
  - ClassicalFPP.EnvelopingTensorLift
  - ClassicalFPP.RationalInductionBalancing
  - ClassicalFPP.LieRestrictionProjectivity
  - ClassicalFPP.LeftDerivedProjection
  - ClassicalFPP.LieInductionExact
  - ClassicalFPP.LieInductionCompactRestriction
  - ClassicalFPP.LieInductionCompactBaseChange
  - ClassicalFPP.ZuckermanLieRestrictionTensor
  - ClassicalFPP.ZuckermanLieRestrictionAdjoint
  declarations:
  - ClassicalFPP.Representations.restrictLieFunctor
  - ClassicalFPP.Representations.restrictLieTensorIso
  - ClassicalFPP.Representations.restrictLieFiniteDualIso
  - ClassicalFPP.Representations.restrictLieTensorDualIso
  - ClassicalFPP.Representations.restrictLie_transposeTensorEvaluation
  - ClassicalFPP.RationalInduction.lieInducedHomEquiv
  - ClassicalFPP.RationalInduction.lieInduction_map_generator
  - ClassicalFPP.RationalInduction.lieInductionAdjunction
  - ClassicalFPP.RationalInduction.pairInducedTensorHom
  - ClassicalFPP.RationalInduction.pairInducedTensorHom_generator
  - ClassicalFPP.RationalInduction.pairInducedTensorLinearEquiv
  - ClassicalFPP.RationalInduction.pairInducedTensorIso
  - ClassicalFPP.RationalCoinduction.lieCoinductionFunctor
  - ClassicalFPP.RationalCoinduction.lieCoinductionAdjunction
  - ClassicalFPP.RationalCoinduction.lieCoinduction_map_counit
  - ClassicalFPP.exists_tensorLift
  - ClassicalFPP.RationalInduction.balances_tangent_of_colinear
  - ClassicalFPP.RationalCoinduction.lieCoinduction_preservesEpimorphisms
  - ClassicalFPP.RationalCoinduction.restrictLie_preservesProjectiveObjects
  - ClassicalFPP.LeftDerived.projectionIsoObj
  - ClassicalFPP.LeftDerived.projectionIso
  - ClassicalFPP.RationalInduction.restrictLie_preservesHomology
  - ClassicalFPP.RationalInduction.lieInduction_preservesMonomorphisms
  - ClassicalFPP.RationalInduction.restrictLie_preservesInjectiveObjects
  - ClassicalFPP.RationalInduction.lieInductionCompactRestrictionIso
  - ClassicalFPP.RationalInduction.zuckermanLieRestrictionIso
  - ClassicalFPP.RationalInduction.zuckermanDerivedLieRestrictionIso
  - ClassicalFPP.RationalInduction.zuckermanLieRestrictionIso_counit
  - ClassicalFPP.RationalInduction.zuckermanLieRestrictionTensor_square
  - ClassicalFPP.RationalInduction.zuckermanDerivedLieRestrictionTensor_square
  - ClassicalFPP.RationalInduction.zuckermanDerivedLieRestriction_adjoint
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Enveloping adjunctions at fixed compact group

**Lemma.** Suppose the complex points of the compact coordinate Hopf algebra separate it. Let $Z$ be a $(\mathfrak h,K)$-module and let $V$ be a $(\mathfrak g,K)$-module. Write $\operatorname{Ind}$ for enveloping induction at fixed $K$. There is a unique pair morphism
$$
\operatorname{Ind}(Z\otimes V|_{\mathfrak h})\longrightarrow (\operatorname{Ind}Z)\otimes V
$$
sending $[1\otimes(z\otimes v)]$ to $[1\otimes z]\otimes v$ for every $z\in Z$ and $v\in V$.

**Proof.** The inclusion of inducing vectors is equivariant for the smaller pair. Its tensor product with the identity of $V|_{\mathfrak h}$ is equivariant for the diagonal actions. Apply the induction adjunction. $\square$

**Theorem.** Under the hypotheses of the preceding lemma, the displayed morphism is an isomorphism of algebraic pair modules.

**Proof.** Put $U=U(\mathfrak g)$ and $W=Z\otimes V$. Let $U$ act on $W$ through the second factor. For $x\in\mathfrak h$, write $R_x$ for right multiplication by $\iota(x)$ on $U$, and write $A_x$ and $D_x$ for the actions on the first and second factors of $W$, respectively. The coproduct map $T$ on $U\otimes W$ satisfies
$$
T(R_x\otimes 1-1\otimes(A_x+D_x))=(R_x\otimes 1-1\otimes A_x)T.
$$
This follows from the right multiplication identity and the commutation of $A_x$ with the action on the second factor. The image of each difference generates the corresponding balancing relations. Thus $T$ and its antipode inverse descend to mutually inverse linear maps. The left multiplication identity shows that the descended forward map is $\mathfrak g$-equivariant. It agrees with the pair morphism on the inducing vectors, which generate over $U$. Hence the original pair morphism is bijective. $\square$

**Lemma.** Let $K$ be an affine algebraic group over $\mathbb C$, and let $(\mathfrak h,K)$ and $(\mathfrak g,K)$ be algebraic pairs with an inclusion $\mathfrak h\subseteq\mathfrak g$ compatible with the rational adjoint actions and the maps from $\operatorname{Lie}(K)$. Suppose that the adjoint coaction on $\mathfrak g$ preserves the Lie bracket and differentiates to the adjoint Lie action. Then the functor
$$
Z\longmapsto U(\mathfrak g)\otimes_{U(\mathfrak h)} Z
$$
with its diagonal rational $K$-action is left adjoint to restriction of the Lie action. Lie restriction is exact.

**Proof.** Evaluation on $1\otimes Z$ sends an intertwining map from the induced module to a $(\mathfrak g,K)$-module $Y$ to a $(\mathfrak h,K)$-map $f:Z\to Y$. Conversely, equivariance and the balancing relation extend $f$ uniquely by $u\otimes z\mapsto uf(z)$. The formula commutes with composition in $Y$, and applying it to a morphism of inducing modules proves naturality in $Z$. Thus restriction is a right adjoint and preserves kernels. Restriction preserves epimorphisms because it retains the underlying linear map, so it is exact. $\square$

**Lemma.** For the same inclusion of algebraic pairs, rational enveloping coinduction is right adjoint to Lie restriction.

**Proof.** Let $Z$ be an $(\mathfrak h,K)$-module. Rational coinduction is formed from the enveloping module $\operatorname{Hom}_{U(\mathfrak h)}(U(\mathfrak g),Z)$ by the cofree rational construction with the required differential and equivariant evaluation. Its universal property says that composing with the counit gives a bijection from $(\mathfrak g,K)$-maps into the coinduced module to $(\mathfrak h,K)$-maps from the restricted source into $Z$. Associativity gives naturality in the source. The adjoint functor is determined by this bijection, so its maps commute with the counit. $\square$

**Lemma.** Let $R$ be a complex associative algebra with unit, let $U$ be a projective left $R$-module, and let $W$ be a complex vector space. Given a surjective left $R$-module map $X\to Y$, every $R$-linear map $U\otimes_{\mathbb C}W\to Y$, with $R$ acting on the first factor, lifts to an $R$-linear map $U\otimes_{\mathbb C}W\to X$.

**Proof.** A complex linear section of $X\to Y$ shows that $\operatorname{Hom}_{\mathbb C}(W,X)\to\operatorname{Hom}_{\mathbb C}(W,Y)$ is surjective. This map is $R$-linear for the action on values. The tensor–Hom adjunction and projectivity of $U$ give the lift. $\square$

**Lemma.** For the inclusion of algebraic pairs above, let $V$ be a $(\mathfrak g,K)$-module and $Z$ a $(\mathfrak h,K)$-module. Suppose $F:U(\mathfrak g)\otimes_{\mathbb C}V\to Z$ is $K$-equivariant for the diagonal adjoint action and intertwines left multiplication by the compact tangent image with its action on $Z$. Then
$$
F(ux\otimes v)=F(u\otimes xv)
$$
for all $u\in U(\mathfrak g)$, $v\in V$, and $x$ in the image of $\operatorname{Lie}(K)$ in $\mathfrak g$.

**Proof.** Differentiating equivariance gives the same action on $F(u\otimes v)$ as the vector $F([x,u]\otimes v+u\otimes xv)$. Left equivariance gives $F(xu\otimes v)$ for that action. Subtracting this term from both sides gives the balancing relation. $\square$

**Lemma.** Assume that the compact group has separating complex points and a normalized left Hopf integral, as in [[node:classical_fpp.compact_rational_splitting|the averaging lemma]]. Assume that the image $\mathfrak j$ of its tangent Lie algebra in $\mathfrak g$ is a rational submodule of the adjoint module. Then rational enveloping coinduction preserves epimorphisms, and Lie restriction preserves projective objects.

**Proof.** Let $p:X\to Z$ be an epimorphism of $(\mathfrak h,K)$-modules and let $Y$ be the rational coinduction of $Z$. Induce $Y|_{\mathfrak j}$ to a $(\mathfrak g,K)$-module $I$. The map $I\to Y$ induced by the identity on $Y|_{\mathfrak j}$ is surjective since it maps each inducing vector to the original vector. Compose the map $I\to Y$ with the coinduction counit after Lie restriction. Pull this composite back to $U(\mathfrak g)\otimes_{\mathbb C}Y$. Left freeness, tensor lifting, and averaging give a rational $\mathfrak h$-equivariant lift through $p$. The compact tangent balancing relation makes the lift descend to $I$. Under the adjunction the descended lift gives a map from $I$ to the coinduction of $X$. Its composite with the coinduction of $p$ is the surjection $I\to Y$. This proves that coinduction preserves epimorphisms. The adjunction gives preservation of projective objects under Lie restriction. $\square$

**Lemma.** Let $F,F',A,B$ be additive functors between abelian categories with a natural isomorphism $A\circ F\simeq F'\circ B$. Suppose the source categories of $F$ and $F'$ have enough projectives, $A$ and $B$ are exact, and $B$ preserves projective objects. Then $A\circ L_jF\simeq L_jF'\circ B$ naturally for every $j\geq 0$.

**Proof.** A projective resolution of an object in the source of $F$ maps under $B$ to a projective resolution in the source of $F'$. Apply the ordinary comparison in each degree and take homology. Exactness of $A$ identifies the resulting source with the image under $A$ of the original homology. Lifts of morphisms to projective resolutions prove naturality. $\square$

**Lemma.** Under the same hypotheses, enveloping induction preserves monomorphisms, and Lie restriction preserves injective objects.

**Proof.** Fix ordered bases of $\mathfrak h$ and of a linear complement in $\mathfrak g$. The relative Poincaré–Birkhoff–Witt isomorphism writes each induced module as a direct sum of copies of its inducing module, indexed by the ordered monomials in the complement. For a morphism $f:Z\to W$, the induced map sends $a(1\otimes z)$ to $a(1\otimes f(z))$ for every complement monomial $a$. Thus it acts by $f$ in each coordinate and is injective if $f$ is injective. The adjunction then shows that Lie restriction preserves injective objects. $\square$

**Lemma.** Suppose there are compatible algebraic pairs for both $\mathfrak h\subseteq\mathfrak g$ and $L\to K$, with the hypotheses of the preceding lemmas for each Lie inclusion. Suppose both compact coordinate algebras are Hopf algebras, the complex points of $L$ separate its coordinate algebra, and the four adjoint coactions preserve brackets. Let $\Gamma_{\mathfrak g}$ and $\Gamma_{\mathfrak h}$ denote the Zuckerman functors for $L\to K$ at the indicated Lie algebras. Write $\operatorname{Res}^{K}_{\mathfrak h}$ and $\operatorname{Res}^{L}_{\mathfrak h}$ for Lie restriction at fixed group. For every $j\geq 0$ there is a natural isomorphism
$$
\operatorname{Res}^{K}_{\mathfrak h}\circ R^j\Gamma_{\mathfrak g}
\simeq
R^j\Gamma_{\mathfrak h}\circ\operatorname{Res}^{L}_{\mathfrak h}.
$$

**Proof.** Enveloping induction commutes with restriction along $L\to K$. The balanced tensor product is the same in both orders. For a point of $L$, the point action on the enveloping algebra and on the inducing module is obtained by evaluating the corresponding $K$-coaction at its image in $K$. Hence the actions on the balanced tensor product agree. Separation by points gives equality of the rational coactions, and functoriality follows from the maps on the inducing vectors. Taking right adjoints gives the ordinary Zuckerman comparison. To derive it, apply the comparison to an injective resolution and use that Lie restriction preserves both injective objects and cohomology. $\square$
