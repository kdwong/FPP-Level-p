---
id: classical_fpp.pair_coinvariant_adjunction
title: Simultaneous coinvariants of an algebraic pair
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.pair_tensor_exactness
- classical_fpp.compact_coinvariant_averaging
- classical_fpp.rational_exterior_duality
- classical_fpp.zuckerman_compact_multiplicities
- classical_fpp.finite_pair_tensor_duality
- classical_fpp.zuckerman_tensor_projection
source:
  spans:
  - artifact: proof-classicalfpp-pairtensorcoinvariantadjunction
    locator: line 131, ClassicalFPP.Representations.tensorCoinvariantAdjunction_homEquiv_factor
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairCoinvariantAdjunction
  - ClassicalFPP.CompactMultiplicityCoinvariants
  - ClassicalFPP.PairFiniteBidual
  - ClassicalFPP.PairTensorCoinvariantAdjunction
  - ClassicalFPP.TrivialTensorRestriction
  declarations:
  - ClassicalFPP.Representations.coinvariantSpace
  - ClassicalFPP.Representations.coinvariantHomLinearEquiv
  - ClassicalFPP.Representations.coinvariantAdjunction
  - ClassicalFPP.Representations.coinvariantRelations_eq_compact
  - ClassicalFPP.Representations.compactCoinvariantHomEquiv
  - ClassicalFPP.Representations.compactCoinvariantHomEquiv_postcomp
  - ClassicalFPP.Representations.compactCoinvariantHomEquiv_precomp
  - ClassicalFPP.Representations.finiteDualModuleBidualIso
  - ClassicalFPP.Representations.tensorCoinvariantAdjunction
  - ClassicalFPP.Representations.restrictCompactTrivialTensorIso
  - ClassicalFPP.Representations.restrictCompactTrivialNatIso
  - ClassicalFPP.Representations.restrictCompactTrivialTensorIso_factor
  - ClassicalFPP.Representations.tensorCoinvariantAdjunction_homEquiv_factor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous coinvariants of an algebraic pair

**Definition.** Let $(\mathfrak a,H)$ be an algebraic pair with coordinate Hopf algebra $C$. For a pair module $X$ with coaction $\delta_X$, define $X_{(\mathfrak a,H)}$ to be the quotient of $X$ by the span of $xv$ and $(1\otimes f)\delta_X(v)-f(1)v$ for $x\in\mathfrak a$, $v\in X$, and $f\in C^*$.

**Theorem.** The functor $X\mapsto X_{(\mathfrak a,H)}$ is left adjoint to the functor $W\mapsto W_{\mathrm{triv}}$. If the tangent map $\operatorname{Lie}(H)\to\mathfrak a$ is surjective, $X_{(\mathfrak a,H)}$ is the rational compact coinvariant quotient $X_H$. The identification of $(X\otimes T^\vee)_H$ with $\operatorname{Hom}_{(\mathfrak a,H)}(T,X)$ commutes with precomposition by $a\colon T\to T^\prime$. On coinvariants the corresponding map is induced by $1_X\otimes a^\vee$.

**Proof.** A linear map $F:X\to W$ annihilates each $xv$ precisely when it intertwines the Lie algebra actions into $W_{\mathrm{triv}}$. It annihilates the differences indexed by $f\in C^*$ precisely when $(F\otimes 1)\delta_X(v)=F(v)\otimes1$ for every $v$, since linear functionals on $C$ separate the coefficients of each tensor. This is the compact intertwining condition. The universal property of the quotient gives the natural adjunction. If $x$ lies in the image of the tangent map, the differential identity writes $xv$ as $(1\otimes f)\delta_X(v)$ for a tangent functional $f$. Such a functional vanishes on $1$. Hence surjectivity makes all Lie relations compact relations as well. $\square$

**Proposition.** Suppose the tangent map is surjective, complex points separate $C$, and $C$ is the direct sum of finite-dimensional subcoalgebras with a trivial summand $\mathbb C\,1$. For a finite-dimensional pair module $T$ with contragredient $T^\vee$, there is an isomorphism $(X\otimes T^\vee)_{(\mathfrak a,H)}\simeq\operatorname{Hom}_{(\mathfrak a,H)}(T,X)$ natural in $X$.

**Proof.** The preceding theorem identifies the source with the compact coinvariants. Averaging identifies those coinvariants with compact invariants, and switching tensor factors identifies the latter with the invariants in $T^\vee\otimes X$. Evaluation of a dual tensor gives a compact equivariant map $T\to X$. Surjectivity of the tangent map makes that map Lie equivariant. Averaging, switching factors, and evaluating a dual tensor commute with postcomposition in $X$. $\square$

**Proposition.** Suppose the complex points of the compact factor separate its coordinate Hopf algebra. For a finite-dimensional pair module $T$, the functor $X\mapsto(X\otimes T^\vee)_{(\mathfrak a,H)}$ is left adjoint to $W\mapsto W_{\mathrm{triv}}\otimes T$. When restriction changes only the compact group, restricting $W_{\mathrm{triv}}\otimes T$ is naturally isomorphic to tensoring $W_{\mathrm{triv}}$ with the restriction of $T$, provided the smaller compact factor also satisfies point separation.

**Proof.** Evaluation identifies $T$ with its double contragredient. The two negative signs in the infinitesimal actions cancel, and the two inversions in the compact actions cancel. Point separation then proves equivariance for the rational compact coaction. Compose the tensor–Hom adjunction for $T^\vee$ with the coinvariant adjunction and apply the bidual identification to its right adjoint. For $a\colon T\to T^\prime$, precomposition on coinvariants by the map induced by $1_X\otimes a^\vee$ corresponds to postcomposition by $1_W\otimes a$ on equivariant Hom. This follows from tensor–Hom transposition and the naturality of evaluation into the double contragredient. For the restriction assertion, the trivial action remains trivial under restriction, and restriction commutes with tensor products. The resulting restriction isomorphism commutes with $1_W\otimes a$. $\square$
