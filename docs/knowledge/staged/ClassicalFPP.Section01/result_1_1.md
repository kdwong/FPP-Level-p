---
id: classical_fpp.result_1_1
title: Theorem 1.1 — First-level signatures outside the fundamental parallelepiped
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section01
topics:
- ClassicalFPP.Section01
uses:
- classical_fpp.result_4_3
- classical_fpp.result_5_2
- classical_fpp.result_6_7
- classical_fpp.result_7_4
- classical_fpp.result_8_5
- classical_fpp.result_9_7
- classical_fpp.result_10_2
- classical_fpp.result_11_1
- classical_fpp.compactcase
- classical_fpp.linearforms
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2, 38, Theorem 1.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Proposed final declaration. The statement quantifies over the actual module and its form. The hypotheses
    (D1)–(D5), the existence of witnesses and the family conclusions must all be discharged before asserting this
    theorem in Lean.
---

# First-level signatures outside the fundamental parallelepiped

**Statement.** Let $G_0$ be a connected linear group with simple classical real Lie algebra, $K_0$ a maximal compact subgroup and $K$ its complexification. Let $X$ be an irreducible algebraic Harish–Chandra $(\mathfrak g,K)$-module, $H$ a nondegenerate invariant Hermitian form on $X$, and $\Lambda$ the dominant representative of its real infinitesimal character. Suppose $X$ admits no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$ of the full complex root system, then there exist $v,w\in X_{\leq\mathfrak p}$ with $H(v,v)>0$ and $H(w,w)<0$.

**Proof plan.**

1. Use the classification of the simple classical real Lie algebras and the maximal linear forms. In compact positive rank the compact Borel–Weil realization has strictly positive shifted root pairings and hence is a proper weakly good realization.
2. Apply [[node:classical_fpp.result_5_2|Theorem 5.2]] for a complex group viewed as real. For the real forms use Theorems 4.3 (type $A$), 6.7 and 7.4 (symplectic), 8.5 and 9.7 (real orthogonal, including genuine spin), and 10.2 (quaternionic orthogonal, including its connected spin form).
3. Inflate to the maximal linear form. [[node:classical_fpp.result_11_1|Lemma 11.1]] preserves the exclusion of proper weakly good realizations, the full tested subspace, and both signs. Transport the two vectors back.

**Verification required.** Proposed final declaration. The statement quantifies over the actual module and its form. The hypotheses (D1)–(D5), the existence of witnesses and the family conclusions must all be discharged before asserting this theorem in Lean.

**Direct dependencies.** [[node:classical_fpp.result_4_3|Theorem 4.3]], [[node:classical_fpp.result_5_2|Theorem 5.2]], [[node:classical_fpp.result_6_7|Theorem 6.7]], [[node:classical_fpp.result_7_4|Theorem 7.4]], [[node:classical_fpp.result_8_5|Theorem 8.5]], [[node:classical_fpp.result_9_7|Theorem 9.7]], [[node:classical_fpp.result_10_2|Theorem 10.2]], [[node:classical_fpp.result_11_1|Lemma 11.1]], [[node:classical_fpp.compactcase|The compact classical case]], [[node:classical_fpp.linearforms|Passage from maximal linear forms to all connected linear forms]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.firstLevel_indefinite_of_outsideFPP`. The Lean proof is outstanding.

Manuscript pp. 2, 38. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/01.md#result-1-1).
