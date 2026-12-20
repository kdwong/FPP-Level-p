---
id: classical_fpp.hecke_regular_completion
title: Regular Hecke modules and restriction of contragredients
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.balanced_tensor_adjunction
- classical_fpp.compact_hecke_algebra
- classical_fpp.rational_restricted_dual
- classical_fpp.compact_restriction_zuckerman
source:
  spans:
  - artifact: proof-classicalfpp-compactfinitemultiplicitytests
    locator: line 171, ClassicalFPP.PairModule.finite_compactHom_of_isHarishChandra
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RegularLocalCompletion
  - ClassicalFPP.BalancedTensorRegular
  - ClassicalFPP.RegularRestrictionCompletion
  - ClassicalFPP.CompactContragredient
  - ClassicalFPP.CompactDualRegular
  - ClassicalFPP.CompactDualCompletion
  - ClassicalFPP.PairDualHeckeCompletion
  - ClassicalFPP.PairDualHeckeCompletionNatural
  - ClassicalFPP.PairRestrictedDualRestriction
  - ClassicalFPP.PairHeckeDualTranspose
  - ClassicalFPP.RestrictedDualFiniteSupport
  - ClassicalFPP.CompactRegularDensity
  - ClassicalFPP.CompactFiniteMultiplicityCuts
  - ClassicalFPP.CompactFiniteMultiplicityTests
  declarations:
  - ClassicalFPP.BalancedTensor.regularLocalCompletionEquiv
  - ClassicalFPP.BalancedTensor.exists_regularMap_eq_on_finset
  - ClassicalFPP.BalancedTensor.regularRestrictionEquiv
  - ClassicalFPP.CompactHecke.restrictedDual_fullDualAction
  - ClassicalFPP.CompactHecke.compactDualOrbit
  - ClassicalFPP.CompactHecke.compactDualCompletionEquiv
  - ClassicalFPP.PairHecke.regularCompactRestrictionEquiv
  - ClassicalFPP.PairHecke.pairDualHeckeCompletionEquiv
  - ClassicalFPP.PairHecke.pairDualHeckeCompletionEquiv_evaluation
  - ClassicalFPP.PairHecke.pairDualHeckeCompletionEquiv_natural
  - ClassicalFPP.PairModule.restrictCompactDual
  - ClassicalFPP.PairModule.restrictCompactDual_injective
  - ClassicalFPP.PairHecke.rationalDual_action_has_transpose
  - ClassicalFPP.PairHecke.surjective_restrictedDual_of_separating_finiteSupport
  - ClassicalFPP.CompactHecke.convolutionAntipode_mem_compactHecke
  - ClassicalFPP.CompactHecke.finite_range_compactHecke_of_finiteMultiplicity
  - ClassicalFPP.CompactHecke.finite_range_inverseCut_of_finiteMultiplicity
  - ClassicalFPP.RationalComodule.finite_hom_tensor_of_finiteMultiplicity
  - ClassicalFPP.RationalComodule.finite_hom_conjugate_of_finiteMultiplicity
  - ClassicalFPP.RationalComodule.finite_hom_twist_of_finiteMultiplicity
  - ClassicalFPP.RationalComodule.finite_hom_of_coordinate_simple_tests
  - ClassicalFPP.PairModule.finite_compactHom_of_isHarishChandra
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular Hecke modules and restriction of contragredients

**Statement.** Let $A$ be a complex algebra with a directed system of right local identities $e_s$ satisfying $e_s e_t=e_s$ for $s\subseteq t$. Let $V$ be a left $A$-module. Evaluation on the $e_s$ identifies $\operatorname{Hom}_A(A,V)$ with the space of families $(v_s)_s$ satisfying $e_s v_t=v_s$ for $s\subseteq t$. If a homomorphism $R\to A$ carries such a system for $R$ to one for $A$, restriction from $\operatorname{Hom}_A(A,V)$ to $\operatorname{Hom}_R(R,V)$ is an isomorphism. For a rational compact comodule the full linear dual carries the transpose of the convolution action composed with the Hopf antipode. This action agrees on the rational dual with the action by contraction against the rational coaction. Suppose the coordinate Hopf algebra is the direct sum of finite-dimensional subcoalgebras and has separating complex points. Write $R$ for its compact Hecke algebra and $V^\vee$ for the rational dual of the comodule $V$. Then the full linear dual $V^*$ identifies with $\operatorname{Hom}_R(R,V^\vee)$ by sending $\varphi$ to the map $a\mapsto a\varphi$. For a module $X$ of the algebraic pair, the full dual also identifies with $\operatorname{Hom}_A(A,X^\vee)$ for the pair Hecke algebra $A$. Under this identification evaluation on the embedded compact algebra is again the preceding orbit formula. For an algebraic compact restriction from $(\mathfrak g,K)$ to $(\mathfrak g,L)$ whose coordinate algebras have separating complex points, every rational functional for $K$ remains rational for $L$. Each operator on the rational dual arising from the pair Hecke algebra is the transpose of a linear endomorphism of the original module. The identification with regular-module homomorphisms respects precomposition by a homomorphism of pair modules on full duals and postcomposition by its rational transpose on regular-module homomorphisms. The resulting restriction map $\operatorname{Res}_{L}^{K}(X_K^\vee)\to(\operatorname{Res}_{L}^{K}X)_L^\vee$ is an injective homomorphism of algebraic pair modules.

For every $F\in\operatorname{Hom}_A(A,V)$ and finite subset $S\subset A$, there exists $v\in V$ such that $F(h)=hv$ for every $h\in S$. Thus every prescribed finite set of evaluations of $F$ is realized by a vector of the original module.

**Proof plan.**

1. A regular-module map gives a compatible family by the identity $e_s e_t=e_s$. Given a compatible family, send $a\in A$ to $a v_s$ for any $s$ with $a e_s=a$. A common upper bound for two indices proves independence of the choice and a common right identity proves linearity. The formula also gives $A$-linearity and recovers each $v_s$. Under restriction along $R\to A$ the two evaluations produce the same family.
2. The Hopf antipode reverses convolution. Thus transposition after pullback by the antipode defines a left action on the full dual. The rational coaction and its counit identify the rational dual with a space of functionals, and evaluation intertwines the convolution action with this transposed action.
3. The restriction of an algebraic point is given on representations by pullback of that point along the coordinate map. Pullback commutes with taking inverses, so evaluation satisfies the contragredient identity on the smaller group. The lifting property of the rational dual now gives the restricted homomorphism on comodules. The Lie action is the negative transpose in both realizations, so the map is also equivariant for $\mathfrak g$. Injectivity follows from injectivity of evaluation for the larger rational dual.
4. A Lie algebra generator acts on the dual by negative transposition. Taking sums and reversing products proves the transposition formula for the whole enveloping algebra. Composing with the compact antipode formula and choosing a representative of a Hecke element in the enveloping–compact tensor product gives the asserted linear endomorphism.
5. The regular compact Hecke module is rational. Its coefficient tensor, followed by the orbit map of a full functional, gives a rational functional after applying any compact Hecke element. The regular homomorphism identity follows from the action law and injectivity of evaluation. Conversely, the antipode transforms each local identity into a projection on arguments of full functionals. These projections eventually fix every vector of the original comodule. The compatibility of the regular homomorphism with the local identities then glues its evaluations to a linear functional and proves the inverse identities.
6. The compact Hecke algebra enters the pair Hecke algebra by tensoring with the enveloping unit. Its local identities are eventually right identities on the pair Hecke algebra. Hence restriction to the compact Hecke algebra identifies the regular homomorphisms for the pair with the compact regular homomorphisms and preserves their evaluations on compact elements. The evaluation formula commutes with transposition on compact Hecke elements. For an arbitrary element, a compact right local identity and the module homomorphism property reduce the naturality identity to this formula.

7. Choose a common right local identity $e$ for the finite set $S$ and put $v=F(e)$. For each $h\in S$, the regular homomorphism identity gives $F(h)=F(he)=hF(e)=hv$. $\square$

**Corollary.** Let $f:X\to Y^\vee$ be a morphism of pair modules whose evaluations separate $Y$. Suppose that the transpose of every compact local identity has finite-dimensional image in $Y$. Then $f$ is surjective. Indeed, a rational functional is fixed by some compact local identity. Separation implies that the functionals arising from $f$ span the full dual of the finite-dimensional image of the transposed local identity. Applying that identity to a suitable preimage realizes the given functional.

When the space of equivariant maps from each finite-dimensional rational compact module to $Y$ is finite-dimensional, every compact Hecke operator has finite-dimensional image. To see this, place the operator in a finite-dimensional rational submodule of the regular compact Hecke module. Its values on vectors of $Y$ lie in the image of evaluation on the resulting finite-dimensional space of morphisms. The Hopf antipode preserves the compact Hecke algebra, so the same argument applies to the transposed local identities. Tensoring by a finite-dimensional compact module, conjugation and twisting by a group-like character preserve the multiplicity hypothesis. A normalized integral splits each finite-dimensional compact module into simple summands. It follows that the ordinary Harish–Chandra admissibility test on simple coordinate representations suffices for the multiplicity hypothesis.

**Scope.** The identification with regular-module homomorphisms holds for the full pair Hecke algebra as a linear equivalence. Completed restriction additionally requires comparing the action of the smaller pair on these spaces.
