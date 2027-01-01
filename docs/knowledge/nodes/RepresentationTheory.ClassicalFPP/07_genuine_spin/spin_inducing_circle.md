---
id: classical_fpp.spin_inducing_circle
title: The inducing-circle identity from an original compact occurrence
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_refined_norm
- classical_fpp.spin_cover_smooth
source:
  spans:
  - artifact: proof-classicalfpp-spintwoplaneoccurrencenorm
    locator: line 77, ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_product_occurrence
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CoinducedFibreDifferential
  - ClassicalFPP.CompactCircleOccurrence
  - ClassicalFPP.SpinTwoPlaneOccurrenceNorm
  declarations:
  - ClassicalFPP.CompactSections.evaluation_ne_zero
  - ClassicalFPP.CompactSections.evaluation_imaginary_differential
  - ClassicalFPP.CompactSections.imaginary_differential_of_scalar_curve
  - ClassicalFPP.CompactSections.exists_evaluation_circle_relation
  - ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_compact_occurrence
  - ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_product_occurrence
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The inducing-circle identity from an original compact occurrence

**Theorem.** Let $M$ and $K$ be compact Lie groups, let $\mathfrak m=\mathrm{Lie}(M)$, let $\iota:M\to K$ be a smooth homomorphism, and let $\tau$ be a smooth representation of $K$ on a finite-dimensional complex vector space $V$. Let $\sigma$ be a representation of $M$ on a complex vector space $Y$ such that every vector of $Y$ belongs to a finite-dimensional smooth invariant subspace. Differentiation on these subspaces defines $d\sigma$ on $Y$.

Write $\mathrm{Coind}_{\iota}\sigma$ for the space of functions $F:K\to Y$ satisfying

```math
F(\iota(m)k)=\sigma(m)F(k)\qquad(m\in M,\ k\in K),
```

with $K$ acting by right translation. Suppose that $T:V\to\mathrm{Coind}_{\iota}\sigma$ is a nonzero $K$-intertwining map. Define

```math
\phi(v)=(Tv)(1).
```

Let $L$ be a Lie group, let $\pi$ be a smooth representation of $L$ on the same space $V$, and let $\gamma:\mathbb R\to M$ and $\eta:\mathbb R\to L$ be smooth curves through the identity. Suppose that $t\in\mathbb R$ and a function $c:\mathbb R\to\mathbb C$ satisfy

```math
c(0)=1,\qquad c'(0)=-\mathrm i t,\qquad
\tau(\iota(\gamma(s)))v=c(s)\pi(\eta(s))v\quad(s\in\mathbb R,\ v\in V).
```

Then $\phi\ne0$ and, for

```math
D=\mathrm i\,d\sigma(\gamma'(0)),\qquad A=\mathrm i\,d\pi(\eta'(0)),
```

one has

```math
D\phi(v)=\phi(Av)+t\phi(v)\qquad(v\in V).
```

If $K=K_0\times L$ and $\tau(k_0,\ell)=\chi(k_0)\pi(\ell)$ for a character $\chi:K_0\to\mathbb C^\times$, the group-action identity follows from $\mathrm{pr}_2(\iota(\gamma(s)))=\eta(s)$ by taking $c(s)=\chi(\mathrm{pr}_1(\iota(\gamma(s))))$.

In particular, suppose that $L=\mathrm{Spin}(2b+1)$ with $b\ge1$, that $\pi$ is irreducible and satisfies $\pi(-1)=-\mathrm{id}_V$, and that $\eta$ is its first lifted consecutive plane rotation. Let $\lambda$ be a highest weight for the positive roots $\epsilon_i\pm\epsilon_j$ ($i<j$) and $\epsilon_i$, where $\epsilon_i(\mathrm i\eta_j'(0))=\delta_{ij}$ for the lifted consecutive plane rotations $\eta_j$. Put $\mu_j=\mathrm{Re}\,\lambda_j$, $\delta=(2b-1,2b-3,\ldots,1)$, and $N_b=\|(\tfrac12,\ldots,\tfrac12)+\delta\|^2$, using the Euclidean norm. If $k$ is an integer with $2\le k\le2b+1$ and every eigenvalue $u$ of the actual operator $D$ satisfies $|\mathrm{Re}\,u|\ge k$, then

```math
N_b+(k-\tfrac12)^2\le\|\mu+\delta\|^2+t^2.
```

**Proof.** Evaluation is the Frobenius reciprocity isomorphism on intertwining maps, so $T\ne0$ implies $\phi\ne0$. Naturality of differentiation gives

```math
d\sigma(X)\phi(v)=\phi(d(\tau\circ\iota)(X)v)\qquad(X\in\mathfrak m).
```

Differentiate the prescribed group-action identity at $s=0$. This yields

```math
d(\tau\circ\iota)(\gamma'(0))v
=d\pi(\eta'(0))v-\mathrm i t v.
```

Multiplication by $\mathrm i$ gives the asserted identity. For the product representation, substitute the two projections in its defining action. Applying the preceding refined compact-norm theorem to this actual nonzero evaluation map and the absolute spectrum of $D$ proves the final assertion. $\square$

**Scope.** The compact occurrence gives the nonzero fibre map and its infinitesimal circle identity. The argument allows an infinite-dimensional inducing fibre and both orientations. Applying the inequality to a discrete-series coefficient requires the specified circle action and its absolute spectral bound. The [plane induction hypothesis](../../../paper/admissions.md#the-three-hypotheses-of-section-7) gives the data used in the genuine case.
