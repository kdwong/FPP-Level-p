---
id: classical_fpp.result_9_1
title: Lemma 9.1 — A spherical general linear quotient
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 63, Lemma 9.1
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.SphericalLemma91
  - AlgebraicFPP.GeneralLinearProposition
  declarations:
  - ClassicalFPP.SectionNine.lemma91_real
  - ClassicalFPP.SectionNine.lemma91_quaternionic
  - ClassicalFPP.SectionNine.lemma91_complex
---

# 9.1 — A spherical general linear quotient

**Statement.** Let $J(\nu)$ be a Hermitian spherical quotient for $\mathrm{GL}(s,\mathbb F)$ with decreasing real exponents $\nu_1,\ldots,\nu_s$ on positive real diagonal entries. If $\nu_i-\nu_{i+1}>d_{\mathbb F}$ for some $i$, then $J(\nu)[W_{\mathbb F}(s)]$ contains a negative vector for the invariant form positive on the trivial type.

**Proof.** For $\mathbb C$ use Dong–Wong, §4, as on p. 63. Otherwise choose a gap of nonnegative midpoint $h$ by Hermiticity and put $z_i=\mathbf1_{\nu_i>h}-\mathbf1_{\nu_i<-h}$. Along $\nu+tz$ the internal reversals fix $z$, while the complementary factors are invertible and tend to reflections carrying $z$ to $-z$. The self-adjoint long operator has constant rank and hence constant negative index. The image theorem identifies the quotient by its kernel, including at equal exponents. See pp. 63–64. $\square$

## Lean verification

The real and quaternionic proofs require no external axioms. The complex proof uses the spherical assertion of Dong–Wong with first complex parameter equal to half the real exponent.

[`lemma91_real`](../../../../../lean/AlgebraicFPP/SphericalLemma91.lean#L43) · [`lemma91_quaternionic`](../../../../../lean/AlgebraicFPP/SphericalLemma91.lean#L81) · [`lemma91_complex`](../../../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L189) · [Dependencies](../../../paper/dependence.md)
