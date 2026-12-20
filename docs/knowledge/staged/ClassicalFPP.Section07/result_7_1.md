---
id: classical_fpp.result_7_1
title: Lemma 7.1 — A negative type in a genuine minimal principal series
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_8
- classical_fpp.result_3_9
- classical_fpp.result_3_10
- classical_fpp.result_3_12
- classical_fpp.spin_compact_transition
- classical_fpp.spin_end_algebra
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 23, Lemma 7.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The conditional Clifford transition computations require identification with the normalized intertwiner
    on the actual inducing fiber. Preserve the selected tempered datum along the whole ray, including the odd
    split terminal case with a zero coordinate.
---

# A negative type in a genuine minimal principal series

**Statement.** A representation of $\mathrm{Spin}_0(P,Q)$ is genuine if the central kernel of its map to $\mathrm{SO}_0(P,Q)$ acts by its nontrivial character. Let $G=\mathrm{Spin}_0(c+d,c)$ with either $d=2a+1\geq1$, $c\geq1$, or $d=0$, $c\geq2$. For the two compact defining spaces $E,F$, let $S_E,S_F$ be spin modules, choosing a half-spin in even dimension and the nontrivial $\mathrm{Spin}(1)$ character in dimension one. Let $S'_E$ be the target of Clifford multiplication $E_{\mathbb C}\otimes S_E\to S'_E$. If $J$ is the constituent of a genuine minimal principal series containing $U=S_E\boxtimes S_F$, is Hermitian when $d=0$, and has parameter outside the fundamental parallelepiped, some constituent of $S'_E\boxtimes(F_{\mathbb C}\otimes S_F)$ has a negative vector in $J$ relative to $U$.

**Proof plan.**

1. Compute the character on the group of even subsets of the paired axes, including the full-subset scalar when $d=0$ and $c$ is even. Deduce lowest-type multiplicity one.
2. In odd split rank use an ordinary gap and keep all zero exponents fixed. The vanishing roots and their parabolic are constant. The same tempered summand is selected throughout, and uniqueness of its Langlands datum at the Hermitian starting point establishes its invariance under opposition composed with $\theta$.
3. Apply Clifford multiplication on the moving axes. Verify exchange threshold one and spin end threshold zero, then apply [[node:classical_fpp.result_3_12|Theorem 3.12]].

**Verification required.** The conditional Clifford transition computations require identification with the normalized intertwiner on the actual inducing fiber. Preserve the selected tempered datum along the whole ray, including the odd split terminal case with a zero coordinate.

**Existing declarations.** `ClassicalFPP.SpinClifford.endTransition_eq`, `ClassicalFPP.SpinClifford.endTransition_ne_zero`.

**Direct dependencies.** [[node:classical_fpp.result_2_4|External theorem 2.4]], [[node:classical_fpp.result_3_8|Remark 3.8]], [[node:classical_fpp.result_3_9|Lemma 3.9]], [[node:classical_fpp.result_3_10|Lemma 3.10]], [[node:classical_fpp.result_3_12|Theorem 3.12]], [[node:classical_fpp.spin_compact_transition|The complete compact half-spin transition]], [[node:classical_fpp.spin_end_algebra|The Clifford end-transition identity]].

[Paper, p. 23](../../../../paper/FPP_Classical_Revised.pdf#page=23) · [TeX source, line 1304](../../../../paper/FPP_Classical_Revised.tex#L1304).
