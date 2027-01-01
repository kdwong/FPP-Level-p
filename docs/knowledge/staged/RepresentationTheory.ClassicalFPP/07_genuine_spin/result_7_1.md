---
id: classical_fpp.result_7_1
title: Lemma 7.1 — A negative type in a genuine minimal principal series
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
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
  - artifact: classical-fpp-70
    locator: p. 46, Lemma 7.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSevenDeformation
  declarations:
  - ClassicalFPP.SectionSeven.lemma71
---

# 7.1 — A negative type in a genuine minimal principal series

**Statement.** Take $G_0=\mathrm{Spin}_0(c+d,c)$ with $d=2a+1\geq1$, $c\geq1$, or $d=0$, $c\geq2$. Put $E=\mathbb R^{c+d}$, $F=\mathbb R^c$. Let $J$ be the constituent containing $U=S_E\boxtimes S_F$ of a genuine minimal principal series of real infinitesimal character. If $d=0$ assume $J$ is Hermitian. Outside the fundamental parallelepiped the form positive on $U$ has a negative vector of some type in
```math
S'_E\boxtimes(F_{\mathbb C}\otimes S_F).
```

**Proof.** The restriction to the group of even subsets of paired axes identifies the selected compact constituent. Apply Clifford multiplication on the first row to the moving diagonal. The character, nonvanishing and transition calculations on pp. 46–48 verify the deformation hypotheses on the indicated types. Apply [Theorem 3.12](../../../paper/03.md#L142). $\square$

## Lean verification

The compact transition and Clifford calculations are supporting results. The full assertion includes selection of the genuine constituent and the signs on the quotient.

[`lemma71`](../../../../../lean/ClassicalFPP/SectionSevenDeformation.lean#L88)
