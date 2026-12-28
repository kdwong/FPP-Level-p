---
id: classical_fpp.bernstein_compact_incoming
title: Compact multiplicities of derived Bernstein modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.left_cohomological_induction
- classical_fpp.pair_coinvariant_adjunction
- classical_fpp.zuckerman_compact_multiplicities
- classical_fpp.bernstein_restriction_action
- classical_fpp.compact_lie_bernstein
- classical_fpp.relative_pair_coinvariant_complex
- classical_fpp.bernstein_adjoint_projection
source:
  spans:
  - artifact: proof-classicalfpp-leftcohomologicalrelativemultiplicity
    locator: line 50, ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction_compactHomIsoRelativeHomology
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BernsteinCompactIncoming
  - ClassicalFPP.BernsteinTensorCoinvariants
  - ClassicalFPP.BernsteinCommonAdjunction
  - ClassicalFPP.BernsteinCoinvariants
  - ClassicalFPP.BernsteinTensorCoinvariantProjection
  - ClassicalFPP.BernsteinDerivedCoinvariantProjection
  - ClassicalFPP.BernsteinCompactRelativeProjection
  - ClassicalFPP.BernsteinCompactTensorAction
  - ClassicalFPP.CompactCoinvariantTensorCoherence
  - ClassicalFPP.BernsteinCompactRelativeHomology
  - ClassicalFPP.HomologyComparisonNaturality
  - ClassicalFPP.LeftDerivedProjection
  - ClassicalFPP.LeftCohomologicalRelativeMultiplicity
  declarations:
  - ClassicalFPP.Representations.compactCoinvariantHomIso
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoCoinvariantHomology
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoCoinvariantHomology_precomp
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoCoinvariantHomology_naturality
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso_precomp
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso_reciprocity
  - ClassicalFPP.PairHecke.bernsteinCommonAdjunction
  - ClassicalFPP.PairHecke.bernsteinCoinvariantAdjunction
  - ClassicalFPP.PairHecke.bernsteinCoinvariantIso
  - ClassicalFPP.PairHecke.bernsteinCoinvariantIso_reciprocity
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso_projection
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso_projection_chain
  - ClassicalFPP.Representations.compactCoinvariant_preservesHomology
  - ClassicalFPP.PairHecke.bernsteinDerivedCoinvariantIso
  - ClassicalFPP.PairHecke.bernsteinDerivedCoinvariantIso_naturality
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoCoinvariantHomology_projection
  - ClassicalFPP.PairHecke.bernsteinDerivedCoinvariantIsoRelativeHomology_naturality
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoRelativeHomology_projection
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoRelativeHomology_resolution
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoRelativeHomology_tensorCoefficient
  - ClassicalFPP.Representations.compactCoinvariantHomEquiv_tensor
  - ClassicalFPP.Representations.compactCoinvariantHomIso_tensor
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoRelativeHomology
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoRelativeHomology_precomp
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoRelativeHomology_naturality
  - ClassicalFPP.homologyComparisonIso_map
  - ClassicalFPP.LeftDerived.mapResolutionHom
  - ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction_compactHomIsoRelativeHomology
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact multiplicities of derived Bernstein modules

**Theorem.** Let $B$ denote Bernstein induction at a fixed compact Lie algebra $\mathfrak k$ from $(\mathfrak k,M)$ to $(\mathfrak k,K)$. Assume that the tangent map of $K$ surjects onto $\mathfrak k$, that complex points separate its coordinate Hopf algebra, and that its coordinate Hopf algebra is the direct sum of finite-dimensional subcoalgebras with a trivial summand $\mathbb C\,1$. Let $T$ be a finite-dimensional $(\mathfrak k,K)$-module, let $V$ be a $(\mathfrak k,M)$-module, and let $J_\bullet\to V$ be a projective resolution. For every $n\geq 0$,
$$
\operatorname{Hom}_{(\mathfrak k,K)}\bigl(T,L_nB(V)\bigr)
\simeq H_n\!\left(\bigl(B(J_\bullet)\otimes T^\vee\bigr)_{(\mathfrak k,K)}\right).
$$

**Proof.** The projective resolution computes $L_nB(V)$ as the homology of $B(J_\bullet)$. Compact averaging makes $T$ projective, so the functor of equivariant maps from $T$ is exact and commutes with this homology. The natural compact multiplicity isomorphism identifies that functor with tensoring by $T^\vee$ followed by simultaneous coinvariants. Naturality identifies the differentials in the resulting complexes. For a map $a\colon T\to T^\prime$, precomposition on the space of equivariant maps corresponds to the homology map induced by tensoring with $a^\vee$ and passing to coinvariants in every degree. $\square$

**Theorem.** Retain the preceding notation. Assume that $M$ also satisfies point separation and that its coordinate Hopf algebra decomposes into finite-dimensional subcoalgebras and has a normalized left integral. Let $\mathfrak m$ be the image of its tangent map in $\mathfrak k$, with the induced algebraic pair and adjoint action. Write $\operatorname{Res}T$ for the restriction of $T$ to $(\mathfrak k,M)$. Then there is a natural isomorphism in $V$ of simultaneous coinvariant spaces
$$
\bigl(B(V)\otimes T^\vee\bigr)_{(\mathfrak k,K)}
\simeq \bigl(V\otimes(\operatorname{Res}T)^\vee\bigr)_{(\mathfrak k,M)}.
$$
For each $n\geq 0$, the compact multiplicity of $T$ in $L_nB(V)$ is isomorphic to the degree-$n$ compact relative Lie algebra homology of $(\mathfrak k,\mathfrak m)$ with coefficient $V\otimes(\operatorname{Res}T)^\vee$, computed on rational $M$-coinvariants.

**Proof.** Let $W$ be any complex vector space. The functor on the left is left adjoint to the functor taking $W$ to $\operatorname{Res}(W_{\mathrm{triv}}\otimes T)$. Indeed, the adjunction for the tensor of a contragredient followed by coinvariants leaves a map from $B(V)$ to $W_{\mathrm{triv}}\otimes T$. A single compact local identity fixes this target, since $T$ is finite-dimensional and the action on $W_{\mathrm{triv}}$ is trivial. Bernstein reciprocity therefore gives a map from $V$ into the ordinary restriction of that target, naturally in both variables. That restriction is $W_{\mathrm{triv}}\otimes\operatorname{Res}T$, the right adjoint of the functor on the right. Uniqueness of the left adjoint proves the displayed isomorphism. For $a\colon T\to T^\prime$, the two adjunctions carry the maps induced by $a^\vee$ and $(\operatorname{Res}a)^\vee$ to postcomposition by $1_W\otimes\operatorname{Res}a$. Uniqueness of the adjoint correspondence therefore proves naturality of the displayed isomorphism in the compact type.

Apply the isomorphism to $J_\bullet$. Tensoring with $(\operatorname{Res}T)^\vee$ is exact and preserves projective objects, so the resulting resolution computes the left derived functors of simultaneous coinvariants on $V\otimes(\operatorname{Res}T)^\vee$. The relative projective resolution and its chain comparison identify these with the asserted compact relative homology. The natural transformation given by $1\otimes(\operatorname{Res}a)^\vee$ lifts its coefficient map to the two tensored projective resolutions. Naturality of the derived coinvariant calculation, together with the preceding adjunction comparison, proves that precomposition by $a$ corresponds to the induced map of relative homology. $\square$

**Proposition.** For the normalized left cohomologically induced module of the algebraic parabolic construction, the preceding homology formula holds with $M$ the compact Levi group and $V$ the normalized opposite enveloping coefficient restricted to the compact Lie algebra.

**Proof.** The comparison for restriction to the compact Lie algebra identifies the normalized left cohomologically induced module with the derived compact Bernstein module of that coefficient. Apply the preceding theorem to the differentiated compact Levi pair. $\square$

**Proposition.** Let $B$ denote algebraic Bernstein induction from $(\mathfrak g,M)$ to $(\mathfrak g,K)$. Assume finite-dimensional coalgebra decompositions of the compact coordinate Hopf algebras, separation by algebraic points, and a trivial summand in the larger decomposition. For every $(\mathfrak g,M)$-module $X$ and every finite-dimensional $(\mathfrak g,K)$-module $T$, let
$$
p_{T^\vee,X}:B(X)\otimes T^\vee\longrightarrow B\bigl(X\otimes\operatorname{Res}(T^\vee)\bigr)
$$
be the tensor projection. Let $q_X:(BX)_{(\mathfrak g,K)}\longrightarrow X_{(\mathfrak g,M)}$ be the natural coinvariant comparison, and let $d_T:\operatorname{Res}(T^\vee)\longrightarrow(\operatorname{Res}T)^\vee$ be the contragredient restriction isomorphism. The tensor coinvariant comparison $\eta_{T,X}$ satisfies
$$
\eta_{T,X}=(1_X\otimes d_T)_{(\mathfrak g,M)}\circ
q_{X\otimes\operatorname{Res}(T^\vee)}\circ
(p_{T^\vee,X})_{(\mathfrak g,K)}.
$$
Applying this identity in every degree gives an equality of morphisms of chain complexes.

**Proof.** Transpose the two morphisms through the tensor–coinvariant adjunction and ordinary Bernstein reciprocity. The target of reciprocity is the tensor product of a trivial coefficient space with $T$ and therefore admits a common compact local identity. Compatibility of reciprocity with tensor transposition, together with compatibility of compact restriction with bidual evaluation, identifies the two transposes. The adjunction bijection gives the asserted equality. Every factor is natural in $X$, so the degreewise equality commutes with the differentials of every chain complex. $\square$

**Proposition.** Suppose in addition that the tangent map for $K$ surjects onto $\mathfrak g$. For each projective resolution of $X$ and every degree $n$, the compact multiplicity comparison for $L_nB(X)$ factors through the derived tensor projection for $T^\vee$, followed by the coinvariant comparison for the tensored resolution and the morphism induced by $1\otimes d_T$.

**Proof.** Surjectivity of the tangent map makes the Lie algebra coinvariant relations consequences of the compact coinvariant relations. Compact averaging therefore makes simultaneous coinvariants exact. The canonical homology comparison for the composite of the tensor functor and coinvariants is the composite of the two canonical homology comparisons. Applying that identity to the degreewise tensor–coinvariant factorization and using the natural compact multiplicity isomorphism gives the stated factorization. $\square$
