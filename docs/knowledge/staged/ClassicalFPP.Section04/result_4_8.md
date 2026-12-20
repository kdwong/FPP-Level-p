---
id: classical_fpp.result_4_8
title: Lemma 4.8 — The symplectic end transition
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_8
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 15, Lemma 4.8
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Checked relative to the cited holomorphic-series compact-realization and Knapp--Stein characterization.
    For positive rank, fixed nonzero compact inclusions give the factor $(x-(m+1))/(x+(m+1))$ in the manuscript
    convention and its meromorphic identity. The rank-zero original principal-series calculation gives the
    circle case. The characterization, including the induced-action identities and operator existence, remains
    an explicit axiom; the target factor is proved. The combined build passed with 9763 jobs, and the principal
    axiom check found no sorryAx.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SplitSymplecticEndOriginalKnappStein
  - ClassicalFPP.SplitSymplecticEndRankZeroOriginalSeries
  declarations:
  - ClassicalFPP.SplitSymplecticEnd.symplectic_end_original_knappStein_transition
  - ClassicalFPP.SplitSymplecticEnd.realEndRankZero_weightTwo_scalar_of_normalized_intertwiner
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The symplectic end transition

**Statement.** Put $A=m+1$ and take the inducing datum $\operatorname{sgn}^{A-1}|\cdot|^x\boxtimes H_m$ on $\mathrm{Sp}(2m+2,\mathbb R)$, where $H_m$ has holomorphic discrete parameter $(m,\ldots,1)$ and lowest type $\det^A$, with $H_0=1$. The transition $(A^m,A-1)\to(A+1,A^m)$ has constant $\kappa=A$ in the normalization of [[node:classical_fpp.result_3_7|Lemma 3.7]].

**Proof.**

1. Project the compact-picture derivative to the horizontal-strip target and exclude the derived-Levi term by interlacing.
2. Compute the two tensor Casimir eigenvalues $2A,A-1$ and show that the projection of the active squared line is nonzero. Use the circle formula when $m=0$. $\square$

**Scope.** Checked relative to the cited holomorphic-series compact-realization and Knapp--Stein characterization. For positive rank, fixed nonzero compact inclusions give the factor $(x-(m+1))/(x+(m+1))$ in the manuscript convention and its meromorphic identity. The rank-zero original principal-series calculation gives the circle case. The characterization, including the induced-action identities and operator existence, remains an explicit axiom; the target factor is proved. The combined build passed with 9763 jobs, and the principal axiom check found no sorryAx.

**Existing declarations.** `ClassicalFPP.SplitSymplecticEnd.endComponent_transition_constant`, `ClassicalFPP.SplitSymplecticEnd.active_coefficient_ne_zero`, `ClassicalFPP.SplitSymplecticEnd.end_fiber_dimensions`, `ClassicalFPP.SplitSymplecticEnd.endNormalizedInducingAction_part`.

**Direct dependencies.** [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.result_3_8|Remark 3.8]], [[node:classical_fpp.section_four_proofs|Signed contents, central weights and local constants in Section 4]].

[Paper, p. 15](../../../../paper/FPP_Classical_Revised.pdf#page=15) · [TeX source, line 788](../../../../paper/FPP_Classical_Revised.tex#L788).
