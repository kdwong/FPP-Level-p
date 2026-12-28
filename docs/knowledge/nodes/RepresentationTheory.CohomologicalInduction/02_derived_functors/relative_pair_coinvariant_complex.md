---
id: classical_fpp.relative_pair_coinvariant_complex
title: Coinvariants and differential of the relative projective terms
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.induced_pair_coinvariants
- classical_fpp.relative_pair_resolution
- classical_fpp.relative_enveloping_exactness
- classical_fpp.lie_restriction_induction
- classical_fpp.compact_relative_chain_complex
- classical_fpp.relative_pair_coefficients
source:
  spans:
  - artifact: proof-classicalfpp-relativepaircoinvarianthomology
    locator: line 43, ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_naturality
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativePairExteriorCoinvariants
  - ClassicalFPP.RelativePairCoinvariantBoundary
  - ClassicalFPP.RelativePairCoinvariantChainIso
  - ClassicalFPP.RelativePairCoinvariantHomology
  declarations:
  - ClassicalFPP.LieCochain.relativePairExteriorCoinvariantIso
  - ClassicalFPP.LieCochain.relativePairExteriorCoinvariantIso_mkQ
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantMap_boundary
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantChainIso
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantChainIso_naturality
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_naturality
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Coinvariants and differential of the relative projective terms

**Theorem.** Let $(\mathfrak h,M)\subseteq(\mathfrak g,M)$ be compatible algebraic pairs with $\mathfrak g$ finite-dimensional. Assume that the tangent map of $M$ surjects onto $\mathfrak h$ and that its complex points separate its coordinate Hopf algebra. Let $V$ be an algebraic $(\mathfrak g,M)$-module and set $E_n=\bigwedge^n(\mathfrak g/\mathfrak h)$ and $I_n=\operatorname{Ind}_{\mathfrak h}^{\mathfrak g}E_n$. Then
$$
(E_n\otimes V|_{\mathfrak h})_M\simeq (I_n\otimes V)_{(\mathfrak g,M)}.
$$
The isomorphism takes the class of $\omega\otimes v$ to the class of $[1\otimes\omega]\otimes v$. The map $S_n$ from absolute chains $\bigwedge^n\mathfrak g\otimes V$ to $(I_n\otimes V)_{(\mathfrak g,M)}$ is given by this formula after projecting the exterior factor to $E_n$. With the boundary induced from the standard relative enveloping complex on $I_\bullet$, the maps $S_n$ commute with the chain differentials.

**Proof.** By the tensor identity for induction, $(I_n\otimes V)_{(\mathfrak g,M)}$ is the coinvariant space of the induced $(\mathfrak h,M)$-module with coefficient $E_n\otimes V|_{\mathfrak h}$. Taking coinvariants after induction gives the simultaneous coinvariants of that coefficient. Surjectivity of the tangent map identifies these with its compact coinvariants. The formula on generators follows from the comparison of the adjunction units.

The standard relative boundary is induced from the absolute boundary with enveloping coefficients. In simultaneous coinvariants the image of $(xu)\otimes v$ equals the negative of the image of $u\otimes xv$. Evaluation at the enveloping unit therefore converts the enveloping-coefficient boundary to the boundary with coefficient $V$. This is the asserted identity for $S_n$. $\square$

**Proposition.** Under the same hypotheses, the compact relative Chevalley–Eilenberg chain complex of $V$ is isomorphic to the chain complex $(I_\bullet\otimes V)_{(\mathfrak g,M)}$.

**Proof.** The exterior comparison identifies the compact relative chain term with $(E_n\otimes V|_{\mathfrak h})_M$. The preceding degreewise isomorphism agrees with $S_n$ after precomposition with the projection of absolute chains. Those projections are surjective. Hence the identity for the boundary on absolute representatives gives compatibility with the differential on relative compact coinvariants. A coefficient morphism acts on these representatives by applying the morphism to the second tensor factor. The formula for $S_n$ then proves naturality of the chain isomorphism. $\square$

**Proposition.** Assume in addition that the coordinate Hopf algebra of $M$ has a normalized left integral and that the category of $(\mathfrak g,M)$-modules has enough projectives. For every projective resolution $J_\bullet\to V$ and every $n\geq 0$, the homology of $(J_\bullet)_{(\mathfrak g,M)}$ in degree $n$ is isomorphic to the degree-$n$ compact relative Lie algebra homology of $V$.

**Proof.** The normalized integral gives the standard relative projective resolution $I_\bullet\otimes V\to V$. Both resolutions compute the left derived functors of simultaneous coinvariants. For the standard resolution, the preceding proposition identifies those functors with the homology of the compact relative Chevalley–Eilenberg complex. Tensoring the standard terms with a coefficient morphism lifts that morphism to the augmented resolutions. Naturality of the left derived functor comparison and the chain isomorphism proves that the homology comparison commutes with any lift of the coefficient morphism to the chosen projective resolutions. $\square$
