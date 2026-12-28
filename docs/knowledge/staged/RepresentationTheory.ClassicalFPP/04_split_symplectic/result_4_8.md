---
id: classical_fpp.result_4_8
title: Lemma 4.8 — The symplectic end
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_8
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 29, Lemma 4.8
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SplitSymplecticEndOriginalKnappStein
  - ClassicalFPP.SplitSymplecticEndRankZeroOriginalSeries
  declarations:
  - ClassicalFPP.SplitSymplecticEnd.symplectic_end_original_knappStein_transition
  - ClassicalFPP.SplitSymplecticEnd.realEndRankZero_weightTwo_scalar_of_normalized_intertwiner
---

# 4.8 — The symplectic end

**Statement.** For induction of $\operatorname{sgn}^{A-1}|\cdot|^x\boxtimes H_m$ to $\mathrm{Sp}(2m+2,\mathbb R)$ the transition $(A^m,A-1)\to(A+1,A^m)$ has constant $\kappa=A=m+1$.

**Proof.** Evaluate the highest-weight component of the compact action at the identity as on p. 29. The constant term is $A$ times the parameter coefficient. Apply [Lemma 3.7](../../../paper/03.md#L90), using [Remark 3.8](../../../paper/03.md#L100) when $m=0$. $\square$

## Lean verification

The end calculation retains the specified holomorphic discrete series and normalized intertwining operator.

[`symplectic_end_original_knappStein_transition`](../../../../../lean/ClassicalFPP/SplitSymplecticEndOriginalKnappStein.lean#L28) · [`realEndRankZero_weightTwo_scalar_of_normalized_intertwiner`](../../../../../lean/ClassicalFPP/SplitSymplecticEndRankZeroOriginalSeries.lean#L94)
