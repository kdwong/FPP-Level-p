---
id: classical_fpp.result_9_7
title: Theorem 9.7 — First-level signatures for real spin groups
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_8_5
- classical_fpp.result_9_2
- classical_fpp.result_9_3
- classical_fpp.result_9_4
- classical_fpp.result_9_5
- classical_fpp.result_9_6
- classical_fpp.result_2_6
- classical_fpp.result_2_7
- classical_fpp.result_2_8
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 33–34, Theorem 9.7
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Derive the joint rotation bounds after restricting to every spectator configuration, prove regularity through
    multiple simultaneous sorting walls, and use the selected quotient at each parameter.
---

# First-level signatures for real spin groups

**Statement.** Let $P,Q\ge1$ and $P+Q\ge3$. An irreducible Hermitian Harish–Chandra module for $\operatorname{Spin}_0(P,Q)$ with real infinitesimal character outside the fundamental parallelepiped and no proper weakly good realization has both signs through its first noncompact level.

**Proof plan.**

1. Use 8.5 for nongenuine modules and 9.2–9.3 for the residual genuine case. Permute equal degrees so $j\in I$. Saturating the plane degree bounds on $U$ gives one angular copy and selects an orientation parity. The moving Clifford term projects nontrivially to $V_{\lambda+e_j}\boxtimes S$ by the minuscule tensor rule and the distinct odd weights.
2. On the target use $\sum_{i\in A}|b_i|\le\sum_{a\le|A|}l_a+1_{|A|\ge j}$ for the joint plane weights. A complementary exchange on degrees $L\ge K$ sees $(L,\pm K)$ and possibly $(L+1,\pm(K-1))$ only at $L=k_0$. Moving ends have $x>k/2$; active moving–fixed parameters exceed $(k-l+2)/2$ since $2h>1$.
3. A sorting inversion can occur only when the fixed degree exceeds the moving one. Only normalized lowest local types occur there. At positive equalities remove the common twist and use 9.5–9.6, and at zero preserve the summand selected by $U$. Apply 2.8 to the irreducible quotient and transfer the resulting negative vector.

**Verification required.** Derive the joint rotation bounds after restricting to every spectator configuration, prove regularity through multiple simultaneous sorting walls, and use the selected quotient at each parameter.

**Direct dependencies.** [[node:classical_fpp.result_8_5|Theorem 8.5]], [[node:classical_fpp.result_9_2|Proposition 9.2]], [[node:classical_fpp.result_9_3|Lemma 9.3]], [[node:classical_fpp.result_9_4|Lemma 9.4]], [[node:classical_fpp.result_9_5|Lemma 9.5]], [[node:classical_fpp.result_9_6|Remark 9.6]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.result_2_7|Lemma 2.7]], [[node:classical_fpp.result_2_8|Theorem 2.8]].

Proposed declaration · `ClassicalFPP.spinOrthogonalFirstLevelIndefinite`. The Lean proof is outstanding.

Manuscript pp. 33–34. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-7).
