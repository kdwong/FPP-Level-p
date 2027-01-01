---
id: classical_fpp.spin_refined_norm
title: Refined genuine compact norms and the two-plane implication
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_genuine_norms
- classical_fpp.spin_first_plane_bounds
- classical_fpp.spin_end_norm
source:
  spans:
  - artifact: proof-classicalfpp-spintwoplanenorm
    locator: line 43, ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_inducing_spectrum
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinNormExcess
  - ClassicalFPP.SpinHighestNormExcess
  - ClassicalFPP.SpinTwoPlaneNorm
  declarations:
  - ClassicalFPP.SpinClifford.typeB_shifted_norm_first_excess
  - ClassicalFPP.SpinClifford.genuine_typeB_highestWeight_ge_half
  - ClassicalFPP.SpinClifford.genuine_typeB_first_norm_excess
  - ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_inducing_spectrum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Refined genuine compact norms and the two-plane implication

**Theorem.** Let $b\ge1$, let $V$ be a finite-dimensional complex vector space, let $\pi$ be a smooth representation of $\mathrm{Spin}(2b+1)$ on $V$ with $\pi(-1)=-\mathrm{id}_V$, and let $\lambda=(\lambda_1,\ldots,\lambda_b)$ be a highest weight for the positive roots $\epsilon_i\pm\epsilon_j$ ($i<j$) and $\epsilon_i$, in the coordinates $H_i=i\gamma_i'(0)$ of the lifted consecutive plane rotations, where $\epsilon_i(H_j)=\delta_{ij}$. Put $\mu_i=\mathrm{Re}\,\lambda_i$ for $1\le i\le b$ and $\mu=(\mu_1,\ldots,\mu_b)\in\mathbb R^b$. Define

```math
\delta=(2b-1,2b-3,\ldots,1),\qquad
N_b=\left\|\left(\tfrac12,\ldots,\tfrac12\right)+\delta\right\|^2,
```

where the norm is Euclidean. There exists $a\in\mathbb N$ such that

```math
\mu_1=a+\tfrac12,\qquad
\|\mu+\delta\|^2\ge N_b+a(4b-1+a).
```

Suppose additionally that $\pi$ is irreducible. Put $T=i\,d\pi(\gamma_1'(0))$ for the actual first lifted plane rotation. Let $2\le k\le2b+1$ be an integer, let $t\in\mathbb R$, let $W$ be a complex vector space, and let $D\in\mathrm{End}_{\mathbb C}(W)$. Suppose that a nonzero complex-linear map $\phi:V\to W$ satisfies

```math
D\phi=\phi T+t\phi,\qquad
D w=\eta w,\ w\ne0\ \Longrightarrow\ |\mathrm{Re}\,\eta|\ge k.
```

Then

```math
N_b+\left(k-\tfrac12\right)^2
\le \|\mu+\delta\|^2+t^2.
```

**Proof.** Genuine half-integrality and type $B$ dominance give $\mu_i\ge\tfrac12$ for every $i$. In particular, $\mu_1=a+\tfrac12$ for some $a\in\mathbb N$. The first-coordinate difference is

```math
\left(a+2b-\tfrac12\right)^2
-\left(2b-\tfrac12\right)^2=a(4b-1+a).
```

Every other shifted square is at least its value at $\tfrac12$. Summing proves the refined bound.

The inducing-fibre spectral comparison gives $k\le |t|+\mu_1$. Put $q=k-\tfrac12$. Thus

```math
|t|\ge\max(q-a,0).
```

The numerical two-plane inequality gives

```math
q^2\le a(4b-1+a)+\max(q-a,0)^2
\le a(4b-1+a)+t^2.
```

Combining these inequalities proves the assertion. $\square$

**Scope.** The circle inequality is derived from the stated nonzero map and absolute inducing spectrum. Identifying these objects with the actual isotropic two-plane parabolic and its discrete-series fibre remains outstanding, as do occurrence and multiplicity assertions and the principal-series differential comparison. No uniqueness of the minimizing compact type is asserted at the boundary degree.
