---
id: classical_fpp.compact_lie_bernstein
title: Compact Lie algebra restriction of Bernstein induction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.bernstein_tensor
- classical_fpp.pair_hecke_reconstruction
- classical_fpp.pair_hecke_multipliers
- classical_fpp.lie_restriction_induction
- classical_fpp.compact_lie_zuckerman
- classical_fpp.compact_bernstein_projectivity
source:
  spans:
  - artifact: proof-classicalfpp-compactbernsteincomparison
    locator: line 75, ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction_compactLieIso
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BernsteinLieComparison
  - ClassicalFPP.CompactBernsteinComparison
  declarations:
  - ClassicalFPP.PairHecke.compactLieBernsteinLinearEquiv
  - ClassicalFPP.PairHecke.compactLieBernsteinPairIso
  - ClassicalFPP.PairHecke.bernsteinLieRestrictionIso
  - ClassicalFPP.PairHecke.bernsteinDerivedLieRestrictionIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinDerived_compactLieIso
  - ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction_compactLieIso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact Lie algebra restriction of Bernstein induction

**Theorem.** Let $M\to K$ be a compact group homomorphism defining compact restriction for two algebraic pairs with Lie algebra $\mathfrak g$. Suppose $\mathfrak h\subseteq\mathfrak g$ defines algebraic pairs at both compact groups, that the Lie inclusions intertwine the adjoint coactions and compact tangent maps, and that the coordinate homomorphism is the same in both rows. Suppose the compact coordinate coalgebras have the direct-sum decompositions used for the Hecke construction. Assume complex points separate the coordinate ring of $K$ and the ambient adjoint coaction satisfies the differentiated adjoint and tangent conjugation identities. Let $B_{\mathfrak g}$ and $B_{\mathfrak h}$ be the ordinary Bernstein functors from $M$ to $K$ at the two Lie algebras. Then there is a natural isomorphism
$$
\operatorname{Res}^{K}_{\mathfrak h} B_{\mathfrak g}
\simeq B_{\mathfrak h}\operatorname{Res}^{M}_{\mathfrak h}.
$$
If both source categories have enough projectives, both Lie restriction functors are exact, and the one at $M$ preserves projectives, this comparison holds in each left derived degree.

**Proof.** Evaluate an ambient right-ordered tensor $(1\otimes f)\cdot u$ at a coefficient $x$ by sending it to the compact Bernstein class of $(1\otimes f)\otimes ux$. On the image of the smaller Hecke algebra this agrees with its own Bernstein tensor map. Consequently the evaluation vanishes on the ambient defining differential relations. Compatibility with right convolution on compact tensors gives the compact balancing identity, and right enveloping multiplication transfers to the coefficient by construction. This defines a map on Bernstein induction.

The inclusion of the smaller Hecke algebra defines a map in the opposite direction. It commutes with both right multiplication operations and hence respects the Bernstein balance. The compositions fix the compact generators, which span both Bernstein modules. The inclusion map intertwines left multiplication along the Hecke algebra homomorphism. It therefore intertwines the restricted pair actions. Both maps are natural, as is seen on the same compact generators. Exact Lie restriction preserves homology, and projective preservation at $M$ allows the ordinary comparison to be applied termwise to projective resolutions. $\square$

**Lemma.** Let $\mathfrak q$ be a proper $\theta$-stable parabolic for an algebraic Cartan pair $(\mathfrak g,K)$, let $M=L\cap K$ be its compact Levi group, and let $\mathfrak k$ be the compact Lie algebra. Assume the stated coordinate coalgebra decompositions, separation by complex points for $K$ and $M$, and a normalized left integral on the coordinate Hopf algebra of $M$. For a Levi pair module $Z$, let $I_{\mathfrak q}(Z)$ be the normalized opposite enveloping induction and let $\mathcal L_{\mathfrak q,j}(Z)$ denote normalized left cohomological induction in degree $j$. Then
$$
\operatorname{Res}^{K}_{\mathfrak k}\mathcal L_{\mathfrak q,j}(Z)
\simeq
L_j B_{\mathfrak k}\bigl(\operatorname{Res}^{M}_{\mathfrak k} I_{\mathfrak q}(Z)\bigr).
$$

**Proof.** The compact Lie pairs defined by the parabolic form the required square. Lie restriction is exact at both groups and preserves projectives at the compact Levi group under the integral hypothesis. Evaluate the derived comparison at $I_{\mathfrak q}(Z)$. $\square$
