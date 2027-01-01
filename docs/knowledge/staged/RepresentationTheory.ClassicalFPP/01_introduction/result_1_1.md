---
id: classical_fpp.result_1_1
title: Theorem 1.1 — Indefiniteness on the first noncompact level
kind: theorem
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_3_12
- classical_fpp.result_4_3
- classical_fpp.result_4_5
- classical_fpp.result_4_10
- classical_fpp.result_5_3
- classical_fpp.result_6_4
- classical_fpp.result_7_3
- classical_fpp.result_7_4
- classical_fpp.result_7_5
- classical_fpp.result_8_1
- classical_fpp.result_9_2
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
  - artifact: classical-fpp-70
    locator: p. 2, Theorem 1.1
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Main
  - ClassicalFPP.MainStatement
  - AlgebraicFPP.Paper
  - AlgebraicFPP.ClassicalReferences
  declarations:
  - ClassicalFPP.ABPTV.Theorem11
  - ClassicalFPP.FirstLevelIndefinitenessStatement
  - ClassicalFPP.ABPTV.theorem11_of_classical_cases
  - ClassicalFPP.ABPTV.theorem11_of_genuine_data
---

# 1.1 — Indefiniteness on the first noncompact level

**Statement.** Suppose $G$ is linear and its real Lie algebra is simple of classical type. Let $X$ be an irreducible Hermitian $(\mathfrak g,K)$-module with real infinitesimal character $\Lambda$. Suppose $X$ is not cohomologically induced in the weakly good range from any proper $\theta$-stable parabolic subalgebra. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some $\alpha\in\Pi$, then the invariant Hermitian form takes both signs on $X_{\leq\mathfrak p}$ of [Definition 2.1](../../../paper/02.md#L12).

**Proof.** Suppose the conclusion fails. Orthogonality and nondegeneracy on the isotypic summands permit the normalization in Hypothesis 2.2. For the two symplectic families use §§4–5, for the real orthogonal and spin families use §§6–7, and for the quaternionic orthogonal and remaining type A families use §§8–9. In each case a separated spectrum either gives induction from a proper parabolic or produces opposite signs on the prescribed level. The latter deduction uses [Theorem 2.3](../../../paper/02.md#L35) and, for a deformation, [Theorem 3.12](../../../paper/03.md#L142). For the compact, unitary and complex cases and the passage to connected linear forms, see the proof on pp. 68–69 and [Lemma 10.1](../../../paper/10.md#L7). $\square$

## Lean verification

The combined deduction uses eighteen external assumptions and retains three hypotheses on the genuine series of §7. The integral projection and the special linear cases are independent of these three hypotheses.

[`Theorem11`](../../../../../lean/AlgebraicFPP/Main.lean#L75) · [`FirstLevelIndefinitenessStatement`](../../../../../lean/ClassicalFPP/MainStatement.lean#L9) · [`theorem11_of_classical_cases`](../../../../../lean/AlgebraicFPP/Paper.lean#L49) · [`theorem11_of_genuine_data`](../../../../../lean/AlgebraicFPP/ClassicalReferences.lean#L77) · [Assumptions and proof](../../../paper/dependence.md)
