---
id: classical_fpp.bottom
title: Signature on the selected bottom layer
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.cohom
- classical_fpp.normalized_hermitian_factorization
- classical_fpp.compact_relative_free_vanishing
- classical_fpp.level
- classical_fpp.forms
- classical_fpp.signature_form_transfer
- classical_fpp.lie_induction_shapiro
- classical_fpp.bernstein_compact_shapiro
- classical_fpp.rational_hermitian_dual
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.BottomLayer.DirectBottomLayer
  - SharedGK.Comparison.DerivedEvaluation
  - SharedGK.BottomLayer.BottomLayerEvaluation
  - SharedGK.BottomLayer.IntrinsicBottomLayer
  - SharedGK.BottomLayer.BottomLayerMap
  - SharedGK.LowestTypes.ReadSelection
  - SharedGK.HermitianForms.Inertia
  - SharedGK.HermitianForms.SignatureIndices
  - SharedGK.HermitianForms.NormalizedForms
  declarations:
  - ClassicalFPP.ABPTV.bottomLayerOnGK
  - ClassicalFPP.ABPTV.compactEvaluation_derived_square
  - ClassicalFPP.ABPTV.bottomLayer_evaluation
  - ClassicalFPP.ABPTV.bottomLayerOnGK_range
  - ClassicalFPP.ABPTV.imageInQuotient
  - ClassicalFPP.ABPTV.selectedImage_eq
  - ClassicalFPP.ABPTV.imageInQuotient_eq
  - ClassicalFPP.ABPTV.readSelection_image
  - ClassicalFPP.definiteDimensions
  - ClassicalFPP.inertia
  - ClassicalFPP.inertia_mono
  - ClassicalFPP.BottomLayerFormEmbedding.inertia_le
  - ClassicalFPP.HermitianSignatureDecomposition.inertia_eq
  - ClassicalFPP.ABPTV.finite_isotypic
  - ClassicalFPP.ABPTV.SignatureInclusion
  - ClassicalFPP.ABPTV.SignatureComparison.inclusion
  - ClassicalFPP.ABPTV.SignatureInclusion.normalized
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Signature on the selected bottom layer

**Definition.** Let $(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. Suppose that $\mathfrak q=\mathfrak l+\mathfrak u$ is a proper $\theta$-stable parabolic subalgebra, with Levi pair $(\mathfrak l,L)$, where $L$ is the compact Levi subgroup. Write $\mathfrak k=\operatorname{Lie}K$, let $\mathfrak p$ be the $(-1)$-eigenspace of $\theta$ in $\mathfrak g$, and put $s=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. For a Harish–Chandra module $Z$ of the Levi pair put $M=R^s_{\mathfrak q}(Z)$, with the determinant normalization of cohomological induction. Let $\beta_Z$ denote the bottom-layer morphism into the compact restriction of $M$, obtained by applying the derived compact functor to the ordinary bottom-layer map.

Suppose that a Harish–Chandra module $X$ is exhibited as a subquotient of $M$ by a monomorphism $i\colon U\to M$ and an epimorphism $q\colon U\to X$ in the ambient category of algebraic $(\mathfrak g,K)$-modules. The bottom-layer image for this presentation of $X$ is
$$
I=q\bigl(i^{-1}(\operatorname{im}\beta_Z)\bigr).
$$
For a Hermitian form $h$ and a finite-dimensional complex subspace $T$, let $n_+(h,T)$ and $n_-(h,T)$ be the maximal dimensions of subspaces of $T$ on which $h$ is respectively positive definite and negative definite. Put $\operatorname{in}(h,T)=(n_+(h,T),n_-(h,T))$, ordered componentwise.

**Lemma.** The subspace $I$ is unchanged by the canonical comparisons between algebraic actions and their coordinate presentations.

**Proof.** Write $a$ for the comparison isomorphism on the induced object. It carries the two maps $i$ and $\beta_Z$ to $ai$ and $a\beta_Z$. For every $v\in U$, injectivity of $a$ gives
$$
ai(v)\in\operatorname{im}(a\beta_Z)
\quad\Longleftrightarrow\quad
i(v)\in\operatorname{im}\beta_Z.
$$
An isomorphism of the source of $\beta_Z$ leaves its image unchanged. The canonical comparison on the quotient is the identity on the underlying vectors, so applying $q$ gives the assertion. $\square$

**Proposition.** Fix compatible compact Cartan data. Let $\xi$ and $\mu=\xi+2\rho(\mathfrak u\cap\mathfrak p)$ be corresponding lowest weights of $Z$ and $X$, respectively. Here $2\rho(\mathfrak u\cap\mathfrak p)$ is the sum of the weights of $\mathfrak u\cap\mathfrak p$, counted with multiplicity. Consider every pair $(S,T)$ of isotypic subspaces of $Z$ and $X$ of respective highest weights $\xi+\Delta$ and $\mu+\Delta$, where $S$ occurs and the shifted ambient weight is compact dominant. Suppose that $X$ admits a nondegenerate invariant Hermitian form if and only if $Z$ does. Suppose further that for each pair of such forms $h,b$ on $X,Z$ there is a single $c\in\mathbb R^\times$ such that every indicated pair admits an injection $e\colon S\to T$ satisfying
$$
e(S)\subset I,\qquad h(ev,ew)=c\,b(v,w)\quad(v,w\in S).
$$
Then for each fixed $h$ there exists one nondegenerate invariant Hermitian form $b'$ on $Z$ for which all these injections are isometric and
$$
\operatorname{in}(b',S)
\leq \operatorname{in}(h,T\cap I)
\leq \operatorname{in}(h,T)
$$
for every indicated pair.

**Proof.** Choose $b$ by the assumed equivalence and choose $c$ before fixing a pair of types. Put $b'=cb$. Since $c$ is real and nonzero, $b'$ is Hermitian, invariant and nondegenerate. The isometry assertion follows from the displayed equality.

Each isotypic space is finite-dimensional. Indeed, for a finite-dimensional rational source $E$, the space of compact intertwining maps from $E$ to a Harish–Chandra module $V$ is finite-dimensional by admissibility and a composition series of $E$. Its tensor product with $E$ maps onto the isotypic space by evaluation. A positive definite subspace of $S$ is carried injectively to a positive definite subspace of $T\cap I$. Taking maximal dimensions proves the first inequality for the positive index. Applying the same argument to $-b'$ and $-h$ proves it for the negative index. The inclusion $T\cap I\subseteq T$ gives the two remaining inequalities. This argument permits degeneracy on $T\cap I$. $\square$

**Scope.** The existence of the selected subquotient, the equivalence of Hermiticity and the simultaneous comparison of forms are proved in [Theorem 2.3](../../../paper/02.md#L35). The assertion that a given shifted type already occurs on the first noncompact level requires the additional tensor product calculation in the corresponding application.
