---
id: classical_fpp.spin_extremal_spectrum
title: Extremal generators and the inducing-circle spectral bound
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_inducing_circle
- classical_fpp.spin_refined_norm
source:
  spans:
  - artifact: proof-classicalfpp-spintwoplaneextremalnorm
    locator: line 48, ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_extremal_generators
lean:
  repository: fpp
  modules:
  - ClassicalFPP.Sl2ExtremalSpectrum
  - ClassicalFPP.Sl2TwoSidedSpectrum
  - ClassicalFPP.Sl2PrimitiveSpectrum
  - ClassicalFPP.HarishChandraCircleSpectrum
  - ClassicalFPP.SpinTwoPlaneExtremalNorm
  declarations:
  - ClassicalFPP.Sl2Spectrum.highest_string_lieSpan
  - ClassicalFPP.Sl2Spectrum.highest_spectrum
  - ClassicalFPP.Sl2Spectrum.lowest_spectrum
  - ClassicalFPP.Sl2Spectrum.eigenvalue_iff_of_complementary
  - ClassicalFPP.Sl2Spectrum.two_oriented_spectrum
  - ClassicalFPP.Sl2Spectrum.spectrum_of_sl2_subalgebra_generators
  - ClassicalFPP.Sl2Spectrum.abs_re_ge_of_sl2_subalgebra_generators
  - ClassicalFPP.Sl2Spectrum.harishChandra_imaginary_compact_differential
  - ClassicalFPP.Sl2Spectrum.harishChandra_circle_abs_bound
  - ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_extremal_generators
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extremal generators and the inducing-circle spectral bound

**Theorem.** Let $\mathfrak g$ be a complex Lie algebra and let $Y$ be a complex $\mathfrak g$-module. Let $H,E,F\in\mathfrak g$ satisfy

```math
H\ne0,\qquad [E,F]=H,\qquad [H,E]=2E,\qquad [H,F]=-2F,
```

and put $\mathfrak s=\mathrm{span}_{\mathbb C}\{H,E,F\}$. Fix $k>0$. Suppose that a family of nonzero vectors $(y_a)_{a\in A}$ generates $Y$ as an $\mathfrak s$-module and that every $y_a$ satisfies either

```math
Hy_a=-k y_a,\quad Ey_a=0,
\qquad\text{or}\qquad
Hy_a=k y_a,\quad Fy_a=0.
```

Then every eigenvalue $u$ of $H$ belongs to

```math
\Sigma_k=\{\pm(k+2n):n\in\mathbb N\}\subset\mathbb C,
```

and hence $|\mathrm{Re}\,u|\ge k$. No finite-dimensionality or irreducibility assumption on $Y$ is required. When $\mathfrak g=\mathfrak s$ and $Y$ is irreducible, a highest vector of weight $-k$ gives exactly the negative string, and a lowest vector of weight $k$ gives exactly the positive string. On complementary irreducible invariant subspaces of these two kinds, the set of eigenvalues is their union.

Suppose now that $(Y,\sigma)$ is a Harish–Chandra module for a real Lie group $G$ and a compact group $M$ mapped smoothly into $G$ by $j$, with finite kernel. Let $\mathfrak g=\mathbb C\otimes_{\mathbb R}\,\mathrm{Lie}(G)$ and let $\kappa:\mathfrak g\to\mathrm{End}_{\mathbb C}(Y)$ be its Lie action. For $X\in\mathrm{Lie}(M)$, if

```math
H=\mathrm i\otimes dj(X),
```

Harish–Chandra compatibility identifies the original operators:

```math
\mathrm i\,d\sigma(X)=\kappa(H).
```

Thus the preceding extremal-generator hypotheses prove the absolute spectral bound for the actual compact differential, retaining every residual multiplicity.

In particular, let $L=\mathrm{Spin}(2b+1)$, $b\ge1$, and let $\rho$ be a smooth irreducible representation on a finite-dimensional complex space $U$ with $\rho(-1)=-\mathrm{id}_U$. Use the positive roots $\epsilon_i\pm\epsilon_j$ ($i<j$) and $\epsilon_i$ in the coordinates of the lifted consecutive plane rotations $\eta_i$, normalized by $\epsilon_i(\mathrm i\eta_j'(0))=\delta_{ij}$. Let $\mu$ be the real part of a highest weight and put

```math
\delta=(2b-1,2b-3,\ldots,1),\qquad
N_b=\|(\tfrac12,\ldots,\tfrac12)+\delta\|^2.
```

Let $K_0$ be a group, let $\chi:K_0\to\mathbb C^\times$ be a character, and let $\iota:M\to K_0\times L$ be a homomorphism. Define $\tau(k_0,\ell)=\chi(k_0)\rho(\ell)$, and assume that $\tau\circ\iota$ is smooth. Let $T:U\to\mathrm{Coind}_{\iota}\sigma$ be a nonzero intertwining map, where coinduction consists of functions satisfying $f(\iota(m)q)=\sigma(m)f(q)$, with right translation by $K_0\times L$.

Suppose that a smooth curve $\gamma:\mathbb R\to M$ through the identity satisfies

```math
\mathrm{pr}_2(\iota(\gamma(s)))=\eta_1(s),\qquad
\left.\frac{d}{ds}\chi(\mathrm{pr}_1(\iota(\gamma(s))))\right|_{s=0}=-\mathrm i t,
\quad t\in\mathbb R.
```

If $X=\gamma'(0)$, the preceding extremal-generator hypotheses hold for $H=\mathrm i\otimes dj(X)$, and $2\le k\le2b+1$ is an integer, then

```math
N_b+(k-\tfrac12)^2\le\|\mu+\delta\|^2+t^2.
```

**Proof.** The standard $\mathfrak{sl}_2$ identities give

```math
HF^ny_a=-(k+2n)F^ny_a,\qquad
EF^{n+1}y_a=-(n+1)(k+n)F^ny_a
```

in the highest-weight case, and the corresponding identities with $E,F,H$ replaced by $F,E,-H$ in the lowest-weight case. Since $k+n>0$, each string is nonzero. Its linear span is invariant under $H,E,F$ and equals the cyclic $\mathfrak s$-submodule of its initial vector. The generating hypothesis therefore makes $Y$ a sum of eigenspaces with eigenvalues in $\Sigma_k$. Independence of distinct eigenspaces excludes every other eigenvalue. Irreducibility gives the asserted individual strings of eigenvalues; complementary invariant subspaces give their union.

Harish–Chandra compatibility gives $d\sigma(X)=\kappa(1\otimes dj(X))$ on every finite-dimensional smooth compact subspace. Such subspaces contain every vector of $Y$, so multiplication by $\mathrm i$ proves the operator identity on the entire original fibre. The preceding compact-occurrence theorem now gives the norm inequality, with the absolute spectral bound derived from the extremal generators. $\square$

**Scope.** No independent spectral-gap hypothesis is imposed in the new norm theorem. The prescribed $\mathfrak{sl}_2$ may be a proper subalgebra of the Levi algebra, and the generating family may have arbitrary multiplicity. Identification of the original discrete-series fibre with this extremal-generator description, the actual isotropic two-plane circle embedding, occurrence and multiplicity, and the principal-series differential and Weyl comparison remain outstanding.
