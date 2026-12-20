---
id: classical_fpp.result_6_2
title: Proposition 6.2 — Transfer of the integral orthogonal witnesses
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.result_6_1
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 21, Proposition 6.2
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The exact terminal-zero formula, the unique mixed-parity positive terminal exception of content
    one half, and the mixed-parity zero-interface inequality, including tied endpoints, are proved. Actual
    orthogonal vector-tensor occurrence, the prescribed boundary directions, and bottom-layer transfer remain
    open.
---

# Transfer of the integral orthogonal witnesses

**Statement.** Write $P=2a+\epsilon$, $Q=2b+\delta$, $\epsilon,\delta\in\{0,1\}$. For a lowest compact weight $(\alpha\mid\beta)$ of $\mathrm{SO}_0(P,Q)$ or its spin cover, choose nonnegative even-row terminal signs. Put $y_i=\alpha_i+2(a-i)+\epsilon$ and $z_j=\beta_j+2(b-j)+\delta$. Assume the compact weights are integral. The witnesses of [[node:classical_fpp.result_3_2|Theorem 3.2]] on positive blocks transfer to ambient first-level types. At a terminal zero on an odd-dimensional row with positive content, use the direction raising that row.

**Proof plan.**

1. Analyze the single site one of content $1/2$ in mixed parity. Identify the inward direction on a balanced block and the allowable extension on a crossing block.
2. Check the exterior inequalities at the zero block and apply the orthogonal vector tensor rule, including both allowed signs at an even end.

**Verification required.** The exact terminal-zero formula, the unique mixed-parity positive terminal exception of content one half, and the mixed-parity zero-interface inequality, including tied endpoints, are proved. Actual orthogonal vector-tensor occurrence, the prescribed boundary directions, and bottom-layer transfer remain open.

**Existing declarations.** `ClassicalFPP.SectionSix.terminal_rawContent`, `ClassicalFPP.SectionSix.terminal_odd_positive`, `ClassicalFPP.SectionSix.rawContent_row_gap`, `ClassicalFPP.SectionSix.content_row_gap`, `ClassicalFPP.SectionSix.mixed_singleton_nonpositive`, `ClassicalFPP.SectionSix.mixed_zero_interface`, `ClassicalFPP.SectionSix.strict_compact_boundary`.

**Direct dependencies.** [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.result_6_1|Lemma 6.1]], [[node:classical_fpp.section_six_proofs|Orthogonal contents, residual compact rows and exterior operations in Section 6]].

[Paper, p. 21](../../../../paper/FPP_Classical_Revised.pdf#page=21) · [TeX source, line 1155](../../../../paper/FPP_Classical_Revised.tex#L1155).
