---
id: classical_fpp.result_8_1
title: Lemma 8.1 — The residual determinant character for a quaternionic orthogonal group
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_12
- classical_fpp.result_9_1
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 29, Lemma 8.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Check both allowed signs, the constant on every local end, and the identification of the minimal
    constituent.
---

# The residual determinant character for a quaternionic orthogonal group

**Statement.** Let $d=2r+\delta$, $r\geq1$, $\delta\in\{0,1\}$, and take $\mathrm{SO}^*(2d)$ or its connected spin cover. For $t\in\{0,\pm1/2\}$ when $\det^t$ exists on the chosen compact group, let $J_t(x)$ be the constituent of minimal induction containing $U_t=\det^t$, with its prescribed compact character and reduced-norm exponents $x_1\geq\cdots\geq x_r\geq0$. Put $\mathfrak p^+=\bigwedge^2\mathbb C^d$, $\mathfrak p^-=(\mathfrak p^+)^*$. If the parameter lies outside the fundamental parallelepiped, then for each $\epsilon=\pm1$ such that $\epsilon t\leq0$, the type $U_t\otimes\mathfrak p^\epsilon$ has a negative vector in $J_t(x)$ relative to $U_t$.

**Proof plan.**

1. Restrict $U_t$ to the compact centralizer; show it is lowest of multiplicity one. The spectral pairs are $x_i+1/2,|x_i-1/2|$, with the additional coordinate $|t|$ when $\delta=1$.
2. Move all high pairs at an ordinary gap and all exponents at a terminal violation. On the compact area forms compute the exchange constant two and end constant $1/2+\delta+\epsilon t$.
3. Detect both noncompact directions by multiplication and exclude complementary kernels for the asserted sign.

**Verification required.** Check both allowed signs, the constant on every local end, and the identification of the minimal constituent.

**Direct dependencies.** [[node:classical_fpp.result_2_4|External theorem 2.4]], [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.result_3_12|Theorem 3.12]], [[node:classical_fpp.result_9_1|Lemma 9.1]].

[Paper, p. 29](../../../../paper/FPP_Classical_Revised.pdf#page=29) · [TeX source, line 1566](../../../../paper/FPP_Classical_Revised.tex#L1566).
