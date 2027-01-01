---
id: classical_fpp.parameter_haar_duality
title: Opposite parameters and the common compact Haar form
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.normalized_principal_series
- classical_fpp.compact_section_evaluation
source:
  spans:
  - artifact: proof-classicalfpp-originalparameterhaarduality
    locator: line 68, ClassicalFPP.NormalizedParabolic.exists_parameterCompactActions_commonHaar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicParameterCharacters
  - ClassicalFPP.NormalizedMixedInducing
  - ClassicalFPP.OriginalParameterCompactAction
  - ClassicalFPP.PositiveCompactHaarForm
  - ClassicalFPP.OriginalParameterHaarDuality
  declarations:
  - ClassicalFPP.NormalizedParabolic.parameterCharacter_pair_value
  - ClassicalFPP.NormalizedParabolic.normalizedParameterCharacter_pair_differential
  - ClassicalFPP.NormalizedParabolic.halfModularInducing_mixed_trace
  - ClassicalFPP.NormalizedParabolic.exists_parameterCompactLieAction
  - ClassicalFPP.NormalizedParabolic.compactHaarForm_positive
  - ClassicalFPP.NormalizedParabolic.compactHaarForm_separatingLeft
  - ClassicalFPP.NormalizedParabolic.exists_parameterCompactActions_commonHaar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite parameters and the common compact Haar form

**Theorem.** All Lie groups below are Hausdorff, second countable and finite-dimensional over $\mathbb R$. Let $G$ have closed Lie subgroups $P,K$, where $K$ is compact. Suppose that a Lie subgroup $B\subseteq P$ satisfies $\mathfrak b+\mathfrak k=\mathfrak g$, and that $G$ admits a smooth homomorphism into the units of a complete real normed algebra with injective differential. Let $p:P\to L$ be a smooth homomorphism. Let $M$ be a compact Lie group, and let $k:M\to L$ and $i:P\cap K\to M$ be smooth homomorphisms satisfying $p|_{P\cap K}=ki$. All subgroup inclusions are smooth.

Let $(V,\rho,\sigma)$ be a Levi Harish–Chandra module for $k:M\to L$. Here $V$ is an arbitrary complex vector space: no topology or finite-dimensionality is imposed on $V$. Let $\mathfrak a$ be a finite-dimensional real vector space and let $\ell:P\to\mathfrak a$ be a smooth homomorphism to its additive group, vanishing on $P\cap K$. For $\nu\in\mathrm{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)$, set

```math
\chi_\nu(p)=\exp(\nu(\ell(p))),\qquad \nu^\vee=-\overline\nu,\qquad \kappa=\Delta_P^{1/2}.
```

Here $\Delta_P$ denotes the Haar modular character of $P$.

The original space

```math
W=\mathrm{Ind}_{P\cap K}^{K}(\rho\circ i)_{\mathrm{sm},K\text{-fin}}
```

is the sum of the finite-dimensional $K$-invariant subspaces of coinduction on which $K$ acts smoothly. Coinduction consists of functions satisfying $f(ck)=\rho(i(c))f(k)$ for $c\in P\cap K$, with $K$ acting by right translation. Every $\nu$ admits a complexified $\mathfrak g$-action $\pi_\nu$ on this same space, covariant under the original $K$-action, with its actual compact differential, and with evaluation along $\mathfrak p$ equal to the normalized inducing action

```math
 (\pi_\nu(Y)f)(1)=\delta_\nu(Y)f(1),\qquad
\delta_\nu(Y)=\sigma(dp(Y))+d(\kappa\chi_\nu)(Y)\,\mathrm{id}_V.
```

Suppose further that $\mathfrak g$ has nondegenerate Killing form and a Cartan involution fixing $\mathfrak k$ pointwise, and that the actual half-modular character satisfies

```math
2\,\mathrm{Re}\,d\kappa(Y)=\mathrm{tr}(\mathrm{ad}_{\mathfrak p}Y)\qquad(Y\in\mathfrak p).
```

Let $b$ be a Hermitian form on $V$ invariant under $\rho(M)$ and infinitesimally invariant under the real Lie algebra action $\sigma$. The actions may be chosen for all $\nu$ so that the single form

```math
H(f,g)=\int_K b(f(k),g(k))\,dk
```

is Hermitian, $K$-invariant, independent of $\nu$, and satisfies

```math
H(\pi_\nu(X)f,g)+H(f,\pi_{\nu^\vee}(X)g)=0\qquad(X\in\mathfrak g).
```

If $b$ is positive definite, then $H$ is positive definite and separates the first variable.

**Proof.** The exponential characters satisfy $\overline{\chi_\nu}\chi_{\nu^\vee}=1$. Differentiation along actual exponential curves gives

```math
\overline{d(\kappa\chi_\nu)(Y)}+d(\kappa\chi_{\nu^\vee})(Y)=2\,\mathrm{Re}\,d\kappa(Y).
```

Levi invariance therefore gives the mixed parabolic trace identity for $\delta_\nu$ and $\delta_{\nu^\vee}$. Both characters restrict trivially to $P\cap K$. The existing normalized compact compatibility theorem and the original compact Lie action construction yield $\pi_\nu$ with the stated covariance, differential and evaluation identities. The Cartan involution supplies the compact invariant bilinear form and the vanishing ambient adjoint trace required by the existing mixed Haar theorem. That theorem proves mixed infinitesimal invariance. Its explicit integral formula identifies all resulting forms with the same $H$.

If $f\ne0$, then $f(k_0)\ne0$ for some $k_0\in K$. The scalar function $k\mapsto\mathrm{Re}\,b(f(k),f(k))$ is continuous, nonnegative everywhere and positive at $k_0$. Positivity of Haar measure on nonempty open sets gives $\mathrm{Re}\,H(f,f)>0$. Taking $g=f$ proves separation. $\square$

**Scope.** The trace normalization and the specified smooth group and Levi homomorphisms are retained as geometric hypotheses. The inducing space is arbitrary. Uniqueness and affine parameter dependence for arbitrary inducing spaces are proved in the [separate theorem](../../RepresentationTheory.ClassicalFPP/03_signatures/parameter_affine.md). Identification with the rational compact representation and with classified standard modules, zero-exponent tempered decomposition, Hermitian normalization of the long intertwiner, regular specialization and restricted injectivity remain outstanding. The two authorized representation-theoretic assumptions are unchanged; no additional global assumption is introduced.
