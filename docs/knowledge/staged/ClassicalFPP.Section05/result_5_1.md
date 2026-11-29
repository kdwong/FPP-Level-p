---
id: classical_fpp.result_5_1
title: Lemma 5.1 — Support in a proper complex Levi and strict good range
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section05
topics:
- ClassicalFPP.Section05
uses:
- classical_fpp.complexinput
- classical_fpp.roots
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 12–13, Lemma 5.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Work with the normalized Zhelobenko parameters and both complex Lie algebra factors. In the outer stage
    the strict pairings imply the weak inequalities for the same realization. In a weakly good inner stage, nonvanishing
    and identification of the irreducible module must also be established.
---

# Support in a proper complex Levi and strict good range

**Statement.** Let $\Lambda$ be dominant and $x$ a Weyl element of the complex group. If $x$ fixes the fundamental coweight $\varpi_j^\vee$ and $\langle\Lambda,\alpha_j^\vee\rangle>0$, then $J(\Lambda,-x\Lambda)$ is cohomologically induced in the good range from the Levi obtained by omitting $\alpha_j$.

**Proof plan.**

1. Put $I=\Pi\setminus\{\alpha_j\}$. Both $x$ and the stabilizer $W_\Lambda$ lie in $W_I$. Consequently the entire double coset $W_\Lambda xW_\Lambda$ lies in $W_I$; apply the support-induction theorem including singular parameters.
2. If $\gamma\in\Delta^+\setminus\Delta_I^+$ then $x^{-1}\gamma$ again lies outside the Levi and is positive. Both coroots have strictly positive coefficient on $\alpha_j^\vee$. Therefore $\langle\Lambda,\gamma^\vee\rangle>0$ and $\langle x\Lambda,\gamma^\vee\rangle>0$. These are the two strict good-range inequalities.
3. Identify the inducing irreducible module using nonvanishing of the composite and irreducibility of a nonzero weakly good induction in the inner stage.

**Verification required.** Work with the normalized Zhelobenko parameters and both complex Lie algebra factors. In the outer stage the strict pairings imply the weak inequalities for the same realization. In a weakly good inner stage, nonvanishing and identification of the irreducible module must also be established.

**Direct dependencies.** [[node:classical_fpp.complexinput|The complex-group reduction and its detecting compact types]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.complex_fixed_coweight_good_range`. The Lean proof is outstanding.

Manuscript pp. 12–13. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/05.md#result-5-1).
