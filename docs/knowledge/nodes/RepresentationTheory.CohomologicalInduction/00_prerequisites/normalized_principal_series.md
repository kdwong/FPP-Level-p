---
id: classical_fpp.normalized_principal_series
title: Restricted-root normalization and finite-fibre principal series
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_compact_induction
- classical_fpp.lorentz_root_space
- classical_fpp.compact_section_evaluation
source:
  spans:
  - artifact: proof-classicalfpp-smoothcompactfrobenius
    locator: line 22, ClassicalFPP.CompactSections.smoothFrobenius
lean:
  repository: fpp
  modules:
  - ClassicalFPP.NormalizedParabolicInduction
  - ClassicalFPP.NormalizedInducingSmooth
  - ClassicalFPP.NormalizedCompactRealization
  - ClassicalFPP.NormalizedCompactAffine
  - ClassicalFPP.SmoothCompactFrobenius
  declarations:
  - ClassicalFPP.NormalizedParabolic.halfRootSum_apply
  - ClassicalFPP.NormalizedParabolic.rankOne_halfRootSum
  - ClassicalFPP.NormalizedParabolic.inducing_apply
  - ClassicalFPP.NormalizedParabolic.inducing_comp
  - ClassicalFPP.NormalizedParabolic.inducing_eq_original
  - ClassicalFPP.NormalizedParabolic.principalSeries
  - ClassicalFPP.NormalizedParabolic.finite_multiplicities
  - ClassicalFPP.NormalizedParabolic.lieAction
  - ClassicalFPP.NormalizedParabolic.contMDiff_inducing
  - ClassicalFPP.NormalizedParabolic.contMDiff_inducing_action
  - ClassicalFPP.NormalizedParabolic.exists_compactRealization
  - ClassicalFPP.NormalizedParabolic.exists_affine_compactRealization
  - ClassicalFPP.CompactSections.smoothFrobenius
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Restricted-root normalization and finite-fibre principal series

**Statement.** For restricted roots $\alpha_i\in\mathfrak a^*$ with multiplicities $m_i$, define $\rho=\frac12\sum_i m_i\alpha_i$. For the orthogonal rank-one root space, this gives $\rho(H)=(n-1)/2$ in the fixed normalization. Let $G$ be a finite-dimensional real Lie group with subgroups $P,K$, let $M$ be a group, let $m:P\to M$ and $\log A:P\to\mathfrak a$ be homomorphisms, and let $\delta$ be a finite-dimensional complex representation of $M$. For every complex-valued real linear parameter $\nu$ on $\mathfrak a$, the normalized inducing action is

```math
p\longmapsto\exp\bigl((\nu+\rho)(\log A(p))\bigr)\delta(m(p)).
```

Its restriction to every subgroup on which $\log A$ vanishes is the original compact inducing action. The existing smooth induced representation, its compact-finite part, and its differentiated complex Lie action apply with this explicit shift. If $G=PK$, every finite-dimensional $K$-representation has finite multiplicity in that compact-finite part.

If $P,M$ are real Lie groups, both projections are smooth, and $\delta$ has smooth orbit maps, the normalized orbit maps are smooth. For finite-dimensional $\delta$, the normalized action on $P\times Y$ is jointly smooth. This includes positive-dimensional compact inducing groups $M$.

Suppose additionally that $K$ is a real Lie group, $K\hookrightarrow G$ is smooth, $G=PK$ admits smooth factors $g=p(g)k(g)$, and $\log A$ vanishes on $C=P\cap K$. Restriction to $K$ identifies every normalized compact-finite module $I_\nu$ with the same space $Q$ of smooth compact-finite functions in $\mathrm{Coind}_C^K(\delta\circ m|_C)$. Its inverse is

```math
F\longmapsto\left[g\longmapsto
\exp\bigl((\nu+\rho)(\log A(p(g)))\bigr)\delta(m(p(g)))F(k(g))\right].
```

For every finite-dimensional smooth $K$-representation $U$, evaluation at $1$ gives

```math
\mathrm{Hom}_K(U,I_\nu)\simeq
\mathrm{Hom}_C(U|_C,\delta\circ m|_C).
```

Write $\mathfrak g=\mathrm{Lie}(G)$, let $e_\nu:I_\nu\simeq Q$ denote restriction, and define
$D_\nu(X)=e_\nu dI_\nu(X)e_\nu^{-1}$ for $X\in\mathfrak g_{\mathbb C}$.
For all complex-valued real linear forms $\nu_0,\eta$ on $\mathfrak a$ and all $z\in\mathbb C$,

```math
D_{\nu_0+z\eta}(X)=D_{\nu_0}(X)
+z\bigl(D_{\nu_0+\eta}(X)-D_{\nu_0}(X)\bigr).
```

**Proof plan.**

1. Products and compositions give smooth normalized orbit maps. Expansion in a finite basis gives joint smoothness. Apply smooth induction and differentiate right translations. Under $G=PK$, evaluation at $1$ determines every intertwiner from a finite-dimensional $K$-representation $U$ into the induced representation, giving an injection into $\mathrm{Hom}_{\mathbb C}(U,Y)$, where $Y$ is the inducing space. This proves finite multiplicity.
2. Apply the existing smooth restriction equivalence. The normalized action restricts on $C$ to $\delta\circ m|_C$. Equivariance gives the displayed inverse formula. Frobenius reciprocity restricts to the smooth compact-finite functions because every coefficient of a finite-dimensional smooth orbit is smooth.
3. Differentiate the inverse formula. The compact inducing factor is smooth and independent of $\nu$, while $(\log A)\circ p$ vanishes on $K$. Apply the existing vector-valued affine exponential derivative identity and complexify. $\square$

**Scope.** The assertion retains the full split parameter space and the actual smooth induced action. It does not identify this representation with a classified standard module or establish induction from arbitrary infinite-dimensional tempered fibres, nonvanishing, or the zero-exponent tempered decomposition.
