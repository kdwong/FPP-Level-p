---
id: classical_fpp.hc_module_def
title: Rational Harish–Chandra modules and invariant forms
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.classical_pair_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
lean:
  repository: fpp
  modules:
  - SharedGK.Basic
  - SharedGK.Representations
  - AlgebraicFPP.HCObject
  - AlgebraicFPP.HCForms
  declarations:
  - Langlands.HarishChandra.GK.isHC_iff
  - ClassicalFPP.Representations.isHarishChandra_iff
  - ClassicalFPP.ABPTV.inCoordinates
  - ClassicalFPP.ABPTV.inCoordinates_compact
  - ClassicalFPP.ABPTV.admissible
  - ClassicalFPP.ABPTV.simple_iff_irreducible
  - ClassicalFPP.ABPTV.InvariantHermitianForm
  - ClassicalFPP.ABPTV.InvariantHermitianForm.Nondegenerate
  - ClassicalFPP.ABPTV.InvariantHermitianForm.PositiveDefinite
  - ClassicalFPP.ABPTV.InvariantHermitianForm.nondegenerate_of_positiveDefinite
  - ClassicalFPP.ABPTV.IsHermitian
  - ClassicalFPP.ABPTV.IsUnitarizable
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Rational Harish–Chandra modules and invariant forms

**Definition.** Let $(\mathfrak g,K)$ be an algebraic Harish–Chandra pair over $\mathbb C$. Write $\iota\colon\operatorname{Lie}(K)\hookrightarrow\mathfrak g$ for its Lie algebra embedding. An algebraic $(\mathfrak g,K)$-module is a complex vector space $X$ equipped with a rational representation $\rho$ of $K$ and a Lie algebra representation $\pi$ of $\mathfrak g$ such that
$$
\pi(\operatorname{Ad}(k)Y)=\rho(k)\pi(Y)\rho(k)^{-1},
\qquad
d\rho(A)=\pi(\iota(A))
$$
for all $k\in K$, $Y\in\mathfrak g$ and $A\in\operatorname{Lie}(K)$. A Harish–Chandra module is an algebraic $(\mathfrak g,K)$-module which is finitely generated over $U(\mathfrak g)$ and for which $\dim_{\mathbb C}\operatorname{Hom}_K(T,X)<\infty$ for every irreducible finite-dimensional rational $K$-module $T$.

Fix the real form $\mathfrak g_0$ and the real compact group $K_0$ of the Cartan pair. An invariant Hermitian form on $X$ is a Hermitian sesquilinear form $h$, conjugate-linear in its first argument, satisfying
$$
h(\rho(k)v,\rho(k)w)=h(v,w),
\qquad
h(\pi(Y)v,w)+h(v,\pi(Y)w)=0
$$
for every $k\in K_0$, $Y\in\mathfrak g_0$ and $v,w\in X$. The module is Hermitian if it admits a nondegenerate invariant Hermitian form. It is unitarizable if it admits a positive definite invariant Hermitian form.

**Lemma.** Every positive definite invariant Hermitian form is nondegenerate.

**Proof.** If a vector $v$ belongs to either radical, then $h(v,v)=0$. Positive definiteness implies $v=0$. Thus both radicals vanish. $\square$
