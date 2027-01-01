---
id: classical_fpp.section_three_compact_sorting
title: Compact normalization and the selected sorting comparison
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.parameter_affine
- classical_fpp.rational_level_def
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 17, Lemma 3.11
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeCompactSorting
  - ClassicalFPP.SectionThreeCompactGram
  - ClassicalFPP.SectionThreeSelectedSorting
  declarations:
  - ClassicalFPP.SectionThree.compact_normalized_congruence_on_enveloping_span
  - ClassicalFPP.SectionThree.exists_compact_sorting_gram_projection
  - ClassicalFPP.SectionThree.exists_selected_isotypic_enveloping_generators
  - ClassicalFPP.SectionThree.exists_selected_compact_polynomial_generators
  - ClassicalFPP.SectionThree.selected_isotypic_isometry_of_compact_normalization
  - ClassicalFPP.SectionThree.selected_sorting_isotypic_isometry
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Theorem.** Let $K$ be a group and let $\mathfrak g$ be a complex Lie algebra. Write $\mathcal U=U(\mathfrak g)$. For a semisimple complex representation $V$ of $K$ and a finite-dimensional irreducible representation $\delta$, let $V[\delta]$ denote the sum of the images of all $K$-homomorphisms $\delta\to V$. Fix finite-dimensional irreducible representations $\mu,\tau$ with positive definite $K$-invariant Hermitian forms. All the representations of $K$ considered below are semisimple. Fix a conjugate-linear anti-involution $D\mapsto D^\dagger$ of $\mathcal U$. Invariance of a Hermitian form includes the identities $H(\pi(D)x,y)=H(x,\pi(D^\dagger)y)$ and $H(kx,ky)=H(x,y)$.

Let $V$ be a $(\mathfrak g,K)$-module, let $J_1,J_2$ be irreducible $(\mathfrak g,K)$-modules, and let $q_i:V\to J_i$ be homomorphisms. Suppose that $j:\mu\to V$ is a $K$-homomorphism and that $q_i j\ne0$ for $i=1,2$. Let $H_i$ be nondegenerate invariant Hermitian forms on $J_i$. Suppose that

```math
H_2(q_2u,q_2v)=H_1(q_1u,q_1v)\qquad(u,v\in V[\mu]).
```

For $i=1,2$, choose an $H_i$-self-adjoint retraction $p_i:J_i\to J_i[\tau]$. There is an isometry

```math
e:J_2[\tau]\xrightarrow{\sim}J_1[\tau]
```

satisfying

```math
e\bigl(p_2\pi_2(D)q_2j(u)\bigr)=p_1\pi_1(D)q_1j(u)
\qquad(D\in\mathcal U,\ u\in\mu).
```

In particular, the dimensions and the positive and negative indices of the two restricted forms agree.

**Proof.** Put $C_i=q_i^*H_i$. A compact projection onto $V[\mu]$ is self-adjoint for both $C_1$ and $C_2$. The prescribed normalization therefore gives equality of the rows $C_1(u,-)$ and $C_2(u,-)$ for $u\in V[\mu]$. Invariance under $\mathcal U$ then gives equality of these rows for every $u$ in the span of $\mathcal U V[\mu]$.

Choose a compact retraction $P:V\to V[\tau]$. This retraction is self-adjoint for both pullback forms. Applying its self-adjointness to the preceding equality gives equal Gram coefficients on

```math
P\pi(D)j(u),\qquad D\in\mathcal U,\ u\in\mu.
```

Naturality of the isotypic retractions gives $p_iq_i=q_iP$. The images of the displayed vectors span $J_i[\tau]$: the nonzero compact subspace $q_i j(\mu)$ generates the irreducible module $J_i$ under $\mathcal U$, and $p_i$ is surjective. The restricted forms are nondegenerate by compact isotypic orthogonality. Equality of the Gram coefficients on the two spanning families therefore defines the asserted isometry. The dimension and signature equalities follow. $\square$

**Proposition.** Let $R:V\to W$ intertwine the compact and enveloping actions, and let $q_1:V\to J_1$ and $q_2:W\to J_2$ be the independently specified selected maps. Suppose that $q_1j\ne0$, $q_2Rj\ne0$, and that the two forms have the same normalization on $V[\mu]$ after composition with $R$. There is an isometry between the selected detecting spaces with equal dimensions and equal positive and negative indices.

**Proof.** Apply the preceding theorem to $q_1$ and $q_2R$. Composition with $R$ preserves both intertwining identities, and the prescribed normalization is exactly the normalization required there. $\square$

**Theorem.** Let $V$ have a fixed positive definite $K$-invariant Hermitian form. Let $t\in T$ be a parameter and let $r:T\to\mathbb R$. Suppose that the enveloping actions $\pi_t$ are affine on Lie generators:

```math
\pi_t(X)=A(X)+r(t)B(X)\qquad(X\in\mathfrak g).
```

Let $N_t\subset V$ be stable subrepresentations containing $V[\mu]$, and let $q_t:N_t\to J_t$ intertwine the compact and enveloping actions. Suppose that each $J_t$ is irreducible, that $V[\mu]\ne0$, and that the nondegenerate invariant Hermitian forms $H_t$ satisfy

```math
H_t(q_tu,q_tv)=\langle u,v\rangle\qquad(u,v\in V[\mu]).
```

There are $H_t$-self-adjoint retractions $p_t:J_t\to J_t[\tau]$ for which the vectors

```math
w_{D,u}(t)=p_t\pi_{J_t}(D)q_tu,
\qquad D\in\mathcal U,\ u\in V[\mu],
```

span $J_t[\tau]$ and every Gram coefficient $H_t(w_{D,u}(t),w_{E,v}(t))$ is a complex polynomial in $r(t)$. The subrepresentations $N_t$ may vary with $t$.

**Proof.** Compact isotypic orthogonality supplies fixed projections $P_\mu,P_\tau$ on $V$ that preserve every $N_t$ and commute with the selected maps. Normalization and invariance give

```math
H_t(w_{D,u}(t),w_{E,v}(t))
=\bigl\langle u,P_\mu\pi_t(D^\dagger)P_\tau\pi_t(E)v\bigr\rangle.
```

Every fixed enveloping expression acts polynomially in $r(t)$, by the affine identity on Lie generators and multiplication in $\mathcal U$. The displayed coefficient is therefore polynomial. Irreducibility and the nonzero lowest-type image give the spanning assertion. $\square$

**Specialization.** The preceding results supply the generic sorting comparison and the polynomial generating sections used in the existing Gram specialization theorem. If the sorting maps match these sections on a set whose closure contains an equality parameter, continuity of their polynomial Gram coefficients gives an isometry at that parameter. This argument requires no invariant extension of $H_t$ to the whole induced representation. 

**Scope.** Identifying the selected parabolic sorting maps, their normalizations, and the matching of these specified sections remains necessary in each application.
