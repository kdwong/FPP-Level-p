---
id: classical_fpp.result_4_1
title: Lemma 4.1 — The spherical general linear witness
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.standard
- classical_fpp.image
- classical_fpp.rankone
- classical_fpp.matrix
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 10, Lemma 4.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The threshold is $d$ for positive-real-diagonal exponents. In quaternionic applications an exponent on
    the reduced norm contributes twice its value on this diagonal.
---

# The spherical general linear witness

**Statement.** For $\mathbb F=\mathbb R,\mathbb C,\mathbb H$ set $d=\dim_{\mathbb R}\mathbb F$ and let $W_{\mathbb F}(s)$ be the complexification of the traceless self-adjoint $s\times s$ matrices, $s\ge2$. Let $J(\nu)$ be a Hermitian spherical quotient of $GL(s,\mathbb F)$ with real exponents $\nu_1\ge\cdots\ge\nu_s$ on positive real diagonal entries. If $\nu_i-\nu_{i+1}>d$ for some $i$, the invariant form positive on the spherical line takes a negative value on $J(\nu)[W_{\mathbb F}(s)]$.

**Proof plan.**

1. By compact reciprocity the multiplicity space in the principal series consists of traceless diagonal matrices. For the exchange of positions $i,i+1$ the normalized operator fixes the equal-coordinate hyperplane and acts by $(d-u)/(d+u)$ on $e_i-e_{i+1}$, where $u$ is the exponent difference. Derive this from the rank-one action.
2. Use Hermiticity $\nu_i=-\nu_{s+1-i}$ to reflect the gap so its midpoint $h$ is nonnegative. Put $z_i=\mathbf1_{\nu_i>h}-\mathbf1_{\nu_i<-h}$ and move $\nu$ along $tz$. Factor the long map as $C(t)B$, internally reversing the constant $z$ blocks first. The internal map is fixed and $Bz=z$.
3. Each complementary exchange has difference greater than $d$ and is invertible on the whole multiplicity space. In the limit the exchanges act by their coordinate reflections and their product carries $z$ to $-z$. Consequently $\langle C(t)Bz,z\rangle$ tends to $-\|z\|^2$.
4. The normalized long matrix is Hermitian and has constant rank. Its negative index at $0$ is therefore positive, and the image theorem gives the claimed vector in the spherical quotient.

**Verification required.** The threshold is $d$ for positive-real-diagonal exponents. In quaternionic applications an exponent on the reduced norm contributes twice its value on this diagonal.

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.image|The image of the normalized long intertwiner]], [[node:classical_fpp.rankone|Rank-one normalized transitions]], [[node:classical_fpp.matrix|Constant rank and Hermitian inertia]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.general_linear_spherical_traceless_negative`. The Lean proof is outstanding.

Manuscript pp. 10. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/04.md#result-4-1).
