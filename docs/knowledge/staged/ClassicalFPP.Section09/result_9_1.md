---
id: classical_fpp.result_9_1
title: Lemma 9.1 — The first-level type of a spherical general linear quotient
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 31, Lemma 9.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Construct the spherical quotient on the specified ray and identify the normalized long operator
    on its compact multiplicity spaces before applying the signature argument.
---

# The first-level type of a spherical general linear quotient

**Statement.** Let $\mathbb F=\mathbb R,\mathbb C$ or $\mathbb H$ and $s\geq2$. Write $W_{\mathbb F}(s)$ for the complexification of the real space of traceless self-adjoint $s$-by-$s$ matrices over $\mathbb F$, with the conjugation action of the maximal compact subgroup. Let $J(\nu)$ be a Hermitian spherical quotient of $\mathrm{GL}(s,\mathbb F)$ with real diagonal exponents $\nu_1\geq\cdots\geq\nu_s$. If $\nu_i-\nu_{i+1}>\dim_{\mathbb R}\mathbb F$ for some $i<s$, its $W_{\mathbb F}(s)$-isotypic space has a negative vector relative to the spherical vector.

**Proof plan.**

1. For $\mathbb C$ use the spherical complex-group theorem. For $\mathbb R,\mathbb H$, identify compact multiplicities with the traceless diagonal space. On $e_i-e_{i+1}$ the simple operator has scalar $(d-u)/(d+u)$, with $d=\dim_{\mathbb R}\mathbb F$ and $u=\nu_i-\nu_{i+1}$.
2. Choose a nonnegative gap midpoint $h$ and set $z_i=\mathbf1_{\nu_i>h}-\mathbf1_{\nu_i<-h}$, $\nu(t)=\nu+tz$. Factor the long operator normalized on the spherical line into the fixed internal and the invertible complementary operators.
3. The limiting complementary reflections send $z$ to $-z$. Constant rank of the self-adjoint operator preserves the negative index to $t=0$, and the image theorem identifies it on the quotient.

**Verification required.** Construct the spherical quotient on the specified ray and identify the normalized long operator on its compact multiplicity spaces before applying the signature argument.

**Direct dependencies.** [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]].

[Paper, p. 31](../../../../paper/FPP_Classical_Revised.pdf#page=31) · [TeX source, line 1654](../../../../paper/FPP_Classical_Revised.tex#L1654).
