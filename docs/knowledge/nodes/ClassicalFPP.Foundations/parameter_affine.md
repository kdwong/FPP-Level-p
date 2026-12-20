---
id: classical_fpp.parameter_affine
title: Uniqueness and affine dependence of the original compact Lie actions
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.parameter_haar_duality
- classical_fpp.normalized_principal_series
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 6–8, Lemma 3.6 and Theorem 3.12, affine dependence on the deformation parameter
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactActionUniqueness
  - ClassicalFPP.ParabolicParameterDifferential
  - ClassicalFPP.OriginalParameterAffine
  declarations:
  - ClassicalFPP.CompactSections.covariantAction_ext
  - ClassicalFPP.CompactSections.covariantAction_ext_of_real_span
  - ClassicalFPP.CompactSections.covariantAction_affine_of_real_span
  - ClassicalFPP.NormalizedParabolic.scalarCharacterLieDifferential_eq_mvfderiv
  - ClassicalFPP.NormalizedParabolic.normalizedParameterDifferential_apply
  - ClassicalFPP.NormalizedParabolic.normalizedParameterDifferential_affine
  - ClassicalFPP.NormalizedParabolic.normalizedInducing_affine_real_apply
  - ClassicalFPP.NormalizedParabolic.exists_affine_parameterCompactLieActions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniqueness and affine dependence of the original compact Lie actions

**Theorem.** All Lie groups below are Hausdorff, second countable and finite-dimensional over $\mathbb R$. Write $\mathfrak h_0=\operatorname{Lie}(H)$ and $\mathfrak h_\mathbb C=\mathbb C\otimes_{\mathbb R}\mathfrak h_0$. Let $P,K\subseteq G$ be closed Lie subgroups, with $K$ compact, and suppose that $\mathfrak p_0+\mathfrak k_0=\mathfrak g_0$. All subgroup inclusions are smooth. Let $i:P\cap K\to M$ be a smooth homomorphism to a compact Lie group, let $\rho$ act on a complex vector space $V$, and put
$$
W=\operatorname{Ind}_{P\cap K}^{K}(\rho\circ i)_{\mathrm{sm},K\text{-fin}}.
$$
Here coinduction uses $f(ck)=\rho(i(c))f(k)$ and right translation; $W$ is the sum of its finite-dimensional $K$-invariant subspaces on which $K$ acts smoothly. No topology or finite-dimensionality is imposed on $V$.

A complex-linear operator family $T:\mathfrak g_\mathbb C\to\operatorname{End}_\mathbb C W$ is compact covariant if $k\cdot(T(X)f)=T(\operatorname{Ad}(k)X)(k\cdot f)$ for every $k\in K$, $X\in\mathfrak g_\mathbb C$ and $f\in W$. Such a family is determined by its restriction to $\mathfrak k_0$ and the maps $f\mapsto(T(Y)f)(1)$ for $Y\in\mathfrak p_0$.

More precisely, suppose that $p:P\to L$ and $j:M\to L$ are smooth homomorphisms satisfying $p|_{P\cap K}=ji$, and that $(V,\rho,\sigma)$ is a Harish–Chandra module for $j$. Let $\ell:P\to\mathfrak a$ be a smooth homomorphism to a finite-dimensional real additive group, vanishing on $P\cap K$. Set
$$
\chi_\nu(p)=e^{\nu(\ell(p))},\qquad \kappa=\Delta_P^{1/2},
\qquad \nu\in\operatorname{Hom}_{\mathbb R}(\mathfrak a,\mathbb C),
$$
where $\Delta_P$ is the Haar modular character. The actual character differential satisfies
$$
d(\kappa\chi_\nu)(Y)=d\kappa(Y)+\nu(d\ell(Y)).
$$
Assume that a Lie subgroup $B\subseteq P$ satisfies $\mathfrak b_0+\mathfrak k_0=\mathfrak g_0$ and that $G$ has a smooth homomorphism to the units of a complete real normed algebra with injective differential. The normalized compact Lie actions $\pi_\nu$ on the original space $W$ exist, retain compact covariance and the original compact differential, and satisfy
$$
(\pi_\nu(Y)f)(1)=\bigl(\sigma(dp(Y))+d(\kappa\chi_\nu)(Y)\operatorname{id}_V\bigr)f(1).
$$
For every $\nu,\eta$, every $z\in\mathbb C$, and every $X\in\mathfrak g_\mathbb C$,
$$
\pi_{\nu+z\eta}(X)=\pi_\nu(X)+z\bigl(\pi_{\nu+\eta}(X)-\pi_\nu(X)\bigr).
$$

**Proof.** Compact covariance gives
$$
(T(X)f)(k)=\bigl(T(\operatorname{Ad}(k)X)(k\cdot f)\bigr)(1).
$$
If two covariant families have the same evaluation on the real parabolic and compact tangent images, the spanning hypothesis and complex linearity give the same evaluation on all of $\mathfrak g_\mathbb C$. The displayed identity then gives equality at every $k\in K$, proving uniqueness.

Identify the Lie algebra of $\mathbb C^\times$ with $\mathbb C$ by differentiating the inclusion into $\mathbb C$. The chain rule identifies the scalar character differential with the derivative of its actual scalar-valued function. Since $\ell(1)=0$ and $\kappa(1)=1$, the existing exponential derivative formula gives the asserted character differential and its affine dependence on $\nu$.

The original compact-action construction supplies $\pi_\nu$ for every parameter. Its compact differential is independent of $\nu$, and its parabolic evaluation is affine by the preceding calculation. The stated affine combination is covariant and has the same evaluations as $\pi_{\nu+z\eta}$. Uniqueness for complex-linear operator families proves the formula. $\square$

**Scope.** This assertion requires neither a Cartan involution nor a positive inducing form. Admissibility, finite generation, identification with rational compact induction and classified standard modules, zero-exponent tempered decomposition, the fixed Weyl comparison and Hermitian normalization of the long intertwiner, regular specialization and restricted injectivity remain outstanding. The two authorized external assumptions are unchanged.
