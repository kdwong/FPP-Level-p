---
id: classical_fpp.relative_enveloping_exactness
title: Exactness of the augmented relative enveloping complex
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_enveloping_filtration
- classical_fpp.relative_koszul_symbol
- classical_fpp.polynomial_koszul_homotopy
- classical_fpp.filtered_exactness
source:
  spans:
  - artifact: proof-classicalfpp-relativeenvelopinginduction
    locator: line 196, ClassicalFPP.LieCochain.relativeInductionAugmentation_surjective
lean:
  repository: fpp
  modules:
  - ClassicalFPP.EnvelopingChainEvaluation
  - ClassicalFPP.EnvelopingCoproduct
  - ClassicalFPP.EnvelopingHopf
  - ClassicalFPP.EnvelopingTensorTranslation
  - ClassicalFPP.RelativeGradedKoszul
  - ClassicalFPP.EnvelopingChainResolution
  - ClassicalFPP.RelativeEnvelopingInduction
  declarations:
  - ClassicalFPP.LieCochain.envelopingBoundary_evaluation
  - ClassicalFPP.envelopingCoproduct
  - ClassicalFPP.envelopingCoproduct_natural
  - ClassicalFPP.envelopingCoproduct_coassoc
  - ClassicalFPP.envelopingCoproduct_cocomm
  - ClassicalFPP.envelopingCoproduct_leftCounit
  - ClassicalFPP.envelopingCoproduct_rightCounit
  - ClassicalFPP.envelopingCoproduct_antipodeRight
  - ClassicalFPP.envelopingCoproduct_antipodeLeft
  - ClassicalFPP.envelopingTensorTranslationEquiv
  - ClassicalFPP.envelopingTensorTranslation_mul_ι
  - ClassicalFPP.envelopingTensorTranslation_ι_mul
  - ClassicalFPP.envelopingTensorTranslation_coefficient
  - ClassicalFPP.LieCochain.relativeGradedKoszulEquiv
  - ClassicalFPP.LieCochain.relativeGradedKoszul_boundary
  - ClassicalFPP.LieCochain.relativeEnvelopingGraded_exact
  - ClassicalFPP.LieCochain.relativeEnveloping_exact
  - ClassicalFPP.LieCochain.relativeEnveloping_exact_zero
  - ClassicalFPP.LieCochain.relativeEnvelopingAugmentation_surjective
  - ClassicalFPP.LieCochain.relativeEnveloping_exact_of_finiteDimensional
  - ClassicalFPP.LieCochain.relativeEnvelopingInducedEquiv
  - ClassicalFPP.LieCochain.relativeInductionBoundary
  - ClassicalFPP.LieCochain.relativeInductionBoundary_exact
  - ClassicalFPP.LieCochain.relativeInduction_exact_zero
  - ClassicalFPP.LieCochain.relativeInductionAugmentation_surjective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exactness of the augmented relative enveloping complex

**Statement.** Let $\mathfrak h$ be a complex Lie subalgebra of a complex Lie algebra $\mathfrak a$ with $\dim_{\mathbb C}(\mathfrak a/\mathfrak h)<\infty$. The relative enveloping complex has terms $U(\mathfrak a)\otimes_{U(\mathfrak h)}\bigwedge^n(\mathfrak a/\mathfrak h)$, the relative Chevalley–Eilenberg boundary, and augmentation to the trivial module $\mathbb C$. The differential is $U(\mathfrak a)$-linear. The augmented sequence is exact on the underlying complex vector spaces.

**Proof plan.**

1. Choose an ordered basis of $\mathfrak h$ and an ordered finite basis of a complement. Filter each term by the sum of the enveloping and exterior degrees. In each fixed total degree, the relative Poincaré–Birkhoff–Witt coordinates identify the graded term with the homogeneous polynomial Koszul chains. On each exterior basis product tensored with a monomial the two differentials have the same alternating sum. Linearity gives their equality on the homogeneous term.
2. In positive exterior degree the homogeneous Koszul homotopy divided by total degree gives a preimage of every cycle. Exhaustiveness and exactness of the successive filtration quotients imply exactness of the relative enveloping complex in positive exterior degrees. Interchanging the exterior and enveloping factors identifies the chain terms with the induced modules, and left multiplication on the enveloping factor commutes with the boundary.
3. The kernel of the augmentation is the image of the degree-one boundary, and the class of the unit maps to $1$. This gives exactness at degree zero and surjectivity of the augmentation. $\square$

**Scope.** This proves exactness of the standard relative enveloping complex. The categorical comparison also requires projectivity of its induced terms and a comparison with the derived functors. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)

**Lemma.** Let $U=U(\mathfrak g)$ and let $\epsilon\colon U\to\mathbb C$ be the augmentation. There is a unique algebra homomorphism $\Delta\colon U\to U\otimes U$ satisfying
```math
\Delta(\iota(x))=\iota(x)\otimes 1+1\otimes\iota(x)\qquad(x\in\mathfrak g).
```
It is coassociative and cocommutative, is natural for Lie homomorphisms, and has counit $\epsilon$.

**Proof.** The two tensor factors commute, so the displayed formula defines a Lie homomorphism on $\mathfrak g$. The universal property of $U$ gives $\Delta$. Each asserted identity compares algebra homomorphisms out of an enveloping algebra, so it suffices to check it on Lie generators. For coassociativity both sides are the sum of the three terms with $\iota(x)$ in one factor and $1$ in the other two. The remaining identities follow from symmetry of the two summands, compatibility of the Lie inclusions, and $\epsilon(\iota(x))=0$, respectively. $\square$

**Lemma.** Let $S$ be the linear antiautomorphism of $U$ with $S(\iota(x))=-\iota(x)$. Then $m(1\otimes S)\Delta=m(S\otimes 1)\Delta=\eta\epsilon$, where $m$ is multiplication and $\eta$ is the unit map of $U$.

**Proof.** Both identities hold on scalars and on the Lie generators. Write $\Delta(a)=\sum_i a_i\otimes a'_i$ and $\Delta(b)=\sum_j b_j\otimes b'_j$. If the right identity holds for $a$ and $b$, then the contraction of $\Delta(ab)$ on the right is $\sum_i a_i(\sum_j b_jS(b'_j))S(a'_i)=\epsilon(b)\epsilon(a)1$. For the left identity the corresponding expression is $\sum_j S(b_j)(\sum_i S(a_i)a'_i)b'_j=\epsilon(a)\epsilon(b)1$. The two identities follow by linearity and generation. $\square$

**Lemma.** Let $W$ be a left $U$-module. Write $\Delta(u)=\sum u_{(1)}\otimes u_{(2)}$. The linear maps on $U\otimes W$ given by
```math
u\otimes w\longmapsto\sum u_{(1)}\otimes u_{(2)}w,
\qquad
u\otimes w\longmapsto\sum u_{(1)}\otimes S(u_{(2)})w
```
are inverse to one another.

**Proof.** Coassociativity writes the two composites as $\sum u_{(1)}\otimes (u_{(2)}S(u_{(3)}))w$ and $\sum u_{(1)}\otimes(S(u_{(2)})u_{(3)})w$. In each case the antipode identity contracts the last two factors to the augmentation, and the right counit identity gives $u\otimes w$. $\square$

**Lemma.** Denote the first map in the preceding lemma by $T$ and let $x\in\mathfrak g$. Let $R_x$ and $L_x$ denote right and left multiplication by $\iota(x)$ on $U$, and let $D_x$ be the action of $\iota(x)$ on $W$. Then
```math
T(R_x\otimes 1)=(R_x\otimes 1)T+T(1\otimes D_x),\qquad
T(L_x\otimes 1)=(L_x\otimes 1+1\otimes D_x)T.
```
For every $U$-linear endomorphism $E$ of $W$, both $T$ and its inverse commute with $1\otimes E$.

**Proof.** Expand $\Delta(u\iota(x))$ and $\Delta(\iota(x)u)$ using the two terms of $\Delta(\iota(x))$. Substitution into the formula for $T$ gives the two identities on pure tensors. Commutation with $1\otimes E$ follows because $E$ commutes with the action of every element of $U$, including the images under the antipode. $\square$

**Lemma.** Let $V$ be a $\mathfrak g$-module and let $L\colon\bigwedge^n\mathfrak g\otimes U(\mathfrak g)\to\mathrm{Hom}_{\mathbb C}(V,E)$ be linear. Suppose $L(\omega\otimes\iota(x))(v)=-L(\omega\otimes1)(xv)$ for every $x$, $\omega$, and $v$. Define $F(\omega\otimes v)=L(\omega\otimes1)(v)$. If $\partial_U$ is the boundary for the enveloping coefficient action $x\cdot a=-a\iota(x)$ and $\partial_V$ is the boundary for the given action on $V$, then $L(\partial_U(\eta\otimes1))(v)=F(\partial_V(\eta\otimes v))$ for every $\eta\in\bigwedge^{n+1}\mathfrak g$ and $v\in V$.

**Proof.** The hypothesis is precisely the intertwining identity on the cochain obtained by evaluating $L$ at the enveloping unit. The minus sign in the enveloping coefficient action cancels the minus sign of dual precomposition. Naturality of the cochain differential then gives the stated boundary identity on decomposable exterior vectors, which span the exterior power. $\square$
