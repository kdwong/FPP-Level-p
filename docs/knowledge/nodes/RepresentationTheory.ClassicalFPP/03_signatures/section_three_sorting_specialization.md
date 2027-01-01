---
id: classical_fpp.section_three_sorting_specialization
title: Selected sorting at an equality parameter
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_three_compact_sorting
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 17, Lemma 3.11
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeSortingSpecialization
  declarations:
  - ClassicalFPP.SectionThree.NormalizedSelectedCompactFamily
  - ClassicalFPP.SectionThree.NormalizedSelectedCompactFamily.polynomial_generators
  - ClassicalFPP.SectionThree.selected_sorting_at_equality_of_affine_compact_families
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Theorem.** Let $K$ be a group, let $\mathfrak g_0$ be a real Lie algebra, and set $\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0$. Let $U,\tau$ be finite-dimensional irreducible unitary representations of $K$. A normalized selected compact family over a topological space $T$ consists of the following data. A fixed completely reducible unitary representation $V$ carries actions $\pi_t$ of $\mathcal U(\mathfrak g)$. There are fixed maps $A,B:\mathfrak g\to\mathrm{End}_{\mathbb C}(V)$ and a function $r:T\to\mathbb R$ such that
```math
\pi_t(Y)=A(Y)+r(t)B(Y).
```
For every $t\in T$, a stable compact subrepresentation $N_t\subseteq V$ contains the full $U$-isotypic space, and an equivariant map $q_t:N_t\to J_t$ preserves the enveloping actions. The selected module $J_t$ is irreducible for its compatible compact and Lie actions. Its nondegenerate invariant Hermitian form $H_t$ satisfies
```math
H_t(q_tu,q_tv)=\langle u,v\rangle_V\qquad(u,v\in V[U]),
```
and $V[U]\ne0$. The compact and Lie actions satisfy the usual covariance relation, and the adjoint on $\mathcal U(\mathfrak g)$ is determined by $Y^\dagger=-Y$ for $Y\in\mathfrak g_0$.

Consider two such families, denoted by subscripts $1,2$. Let $t_0\in\overline{T_{\mathrm{reg}}}$, where $T_{\mathrm{reg}}\subseteq T$, and suppose both real coordinate functions $r_1,r_2$ are continuous at $t_0$. Fix a unitary linear isomorphism
```math
L:V_1[U]\longrightarrow V_2[U].
```
For every $t\in T_{\mathrm{reg}}$, suppose there is a compact and enveloping intertwiner $R_t:N_{1,t}\to N_{2,t}$ with
```math
R_tu=Lu\qquad(u\in V_1[U]).
```
Then there is a complex linear isometry
```math
e:J_{2,t_0}[\tau]\longrightarrow J_{1,t_0}[\tau]
```
which is bijective. Thus the selected detecting spaces have equal dimensions and equal positive and negative indices.

**Proof.** Compact invariance gives self-adjoint retractions $p_{i,t}:J_{i,t}\to J_{i,t}[\tau]$. Irreducibility and lowest-type normalization imply that the vectors
```math
p_{1,t}\pi_{1,t}(D)q_{1,t}u,\qquad
p_{2,t}\pi_{2,t}(D)q_{2,t}Lu
\qquad(D\in\mathcal U(\mathfrak g),\ u\in V_1[U])
```
span the respective detecting spaces. Here the enveloping actions in the displayed vectors are those on the selected modules. Invariance and the affine action on $V_i$ express every Gram coefficient as a polynomial in $r_i(t)$. Hence these coefficients are continuous at $t_0$.

For $t\in T_{\mathrm{reg}}$, pull back $H_{1,t}$ and $H_{2,t}$ to $N_{1,t}$ using $q_{1,t}$ and $q_{2,t}R_t$. The two pullbacks agree on the full lowest isotypic space because $L$ is unitary. Compact orthogonality determines their lowest-type rows, and enveloping invariance extends this equality to all translates of that space. Naturality of the isotypic projections therefore gives equality of the displayed Gram coefficients. Continuity extends the equality to $t_0$.

Each restricted detecting form is nondegenerate. Equality of Gram coefficients on spanning families identifies the linear relations among the families and induces the asserted bijective isometry. The dimension and inertia equalities follow. $\square$

**Scope.** The submodules $N_{i,t}$ and selected quotients may vary with $t$. No invariant form on the entire induced representation is assumed. The theorem derives the regular Gram identity, the generating families and their polynomial coefficients. In a sorting application, the specified regular intertwiners and their normalized lowest-type identification must be supplied. An affine line approaching a simultaneous equality is permitted. The theorem requires no sorting operator on the whole induced representation at $t_0$.
