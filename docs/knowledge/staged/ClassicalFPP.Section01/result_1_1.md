---
id: classical_fpp.result_1_1
title: Theorem 1.1 — First-level indefiniteness
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section01
topics:
- ClassicalFPP.Section01
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_4_case
- classical_fpp.result_5_case
- classical_fpp.result_6_case
- classical_fpp.result_7_case
- classical_fpp.result_8_case
- classical_fpp.result_9_case
- classical_fpp.result_10_1
- classical_fpp.main_statement
- classical_fpp.cohom
- classical_fpp.compactcase
- classical_fpp.complexinput
- classical_fpp.linearforms
- classical_fpp.lowest_type_existence
- classical_fpp.first_level_form_restriction
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 2, 33, Theorem 1.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The existing proposition quantifies over supplied Cartan and compact weight data. The comparison
    with the groups of the paper and the proof for each family are outstanding.
---

# First-level indefiniteness

**Statement.** Let $G$ be a connected linear group with simple classical real Lie algebra, $K$ a maximal compact subgroup, and $X$ an irreducible Hermitian Harish-Chandra module with real infinitesimal character. Let $\Lambda$ represent that character in the dominant chamber. Suppose $X$ admits no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $h$ for its invariant form and $\Pi$ for the simple roots of the full complex root system. With $X_{\leq\mathfrak p}$ as in [[node:classical_fpp.result_2_1|Definition 2.1]], $$\exists\alpha\in\Pi:\ \langle\Lambda,\alpha^\vee\rangle>1\quad\Longrightarrow\quad \exists x_+,x_-\in X_{\leq\mathfrak p}:\ h(x_+,x_+)>0>h(x_-,x_-).$$

**Proof plan.**

1. Argue by contradiction using [[node:classical_fpp.result_2_2|Hypothesis 2.2]]. Apply the six family arguments to the remaining noncompact real forms. For $SU(p,q)$ extend the representation by a character of the scalar circle agreeing on the common finite center, and apply Wong. For complex classical groups regarded as real apply Dong and Wong, Sections 2–4.
2. For a compact simple group, good-range induction from the compact Cartan gives the excluded proper realization. For an arbitrary connected linear form, integrate the complexification of a faithful finite-dimensional representation to obtain the finite central quotient of the maximal linear form. Apply [[node:classical_fpp.result_10_1|Lemma 10.1]].

**Verification required.** The existing proposition quantifies over supplied Cartan and compact weight data. The comparison with the groups of the paper and the proof for each family are outstanding.

**Existing declarations.** `ClassicalFPP.FirstLevelIndefinitenessStatement`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.result_2_2|Hypothesis 2.2]], [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_4_case|conclusion of Section 4]], [[node:classical_fpp.result_5_case|conclusion of Section 5]], [[node:classical_fpp.result_6_case|conclusion of Section 6]], [[node:classical_fpp.result_7_case|conclusion of Section 7]], [[node:classical_fpp.result_8_case|conclusion of Section 8]], [[node:classical_fpp.result_9_case|conclusion of Section 9]], [[node:classical_fpp.result_10_1|Lemma 10.1]], [[node:classical_fpp.main_statement|The Lean proposition for Theorem 1.1]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.compactcase|The compact classical case]], [[node:classical_fpp.complexinput|The complex-group reduction and its detecting compact types]], [[node:classical_fpp.linearforms|Passage from maximal linear forms to all connected linear forms]], [[node:classical_fpp.lowest_type_existence|Existence of a lowest type from finite norm values]], [[node:classical_fpp.first_level_form_restriction|Nondegeneracy and real rescaling on the first noncompact level]].

Proposed declaration · `ClassicalFPP.firstLevel_indefinite_of_outsideFPP`.

[Paper, pp. 2, 33](../../../../paper/FPP_Classical_Revised.pdf#page=2) · [TeX source, line 86](../../../../paper/FPP_Classical_Revised.tex#L86).
