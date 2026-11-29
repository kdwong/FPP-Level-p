---
id: classical_fpp.result_3_3
title: Proposition 3.3 — Directions at a compact boundary
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.bottom
- classical_fpp.unitary
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 8–9, Proposition 3.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Use only permitted switches, which preserve the given irreducible module. The orientation at a trapezoid
    must match the semi-spherical theorem whenever the component extends beyond the crossing block.
---

# Directions at a compact boundary

**Statement.** Let a fundamental unitary chain have no signed spectral coordinate in $(\ell,h)$, where $h-\ell>1$. If a content lies in the gap, a block centered there or an adjacent block also centered there supplies opposite signs on a lowest type and a first-level type. If all contents are at most $\ell$ and a block reaches $h$ at an upper endpoint, the witnesses occur on that block or on a subchain ending there and extending toward larger contents. External boundaries separated by content gaps greater than one satisfy the bottom-layer tests for these witnesses.

**Proof plan.**

1. For a change raising row $R$ and lowering row $D$, require strict decrease in $R$ before the support and in $D$ after it. A block centered at $\gamma$ in the gap has no unmatched entry and has every exponent $\ge\max(h-\gamma,\gamma-\ell)>1/2$. Apply [[node:classical_fpp.result_3_2|Lemma 3.2]] to a parallelogram. For a rectangle use (U2); if neither direction meets both tests, the same row is obstructed at both ends. The neighboring contents are $\gamma\pm 1/2$, and at least one is in the gap.
2. For the second assertion put $H=\{i:\gamma+x_i\ge h\}$. Then $x_i>1$ for $i\in H$ and $x_i-x_j\ge h-\ell>1$ for $j\notin H$. This suffices on a parallelogram. On a rectangle or trapezoid choose a lowered row with strict smaller-content boundary. Orient switchable predecessors with smaller-content endpoint in the lowered row.
3. Extend toward larger contents while the outer raised-row inequality is an equality. The facing sites are two apart, the intermediate site is vacant, and the endpoints cannot both be double. Thus every join is one of the three joins defining a semi-spherical component, and an adjoined parallelogram has fixed orientation. For a trapezoid the shorter row is strict at both ends; a genuine extension therefore raises the longer row.
4. Apply (U3) on the resulting component. The raising boundary is now strict; the lowering takes place either at an internal strict plateau boundary or at the chosen strict outer boundary. For an isolated rectangular or trapezoidal block, determinant twist and conjugation of the spherical quotient give either direction. Transfer the chosen sign by the bottom layer.

**Verification required.** Use only permitted switches, which preserve the given irreducible module. The orientation at a trapezoid must match the semi-spherical theorem whenever the component extends beyond the crossing block.

**Direct dependencies.** [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_3_2|Lemma 3.2]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.unitary|Directional signatures for unitary groups]].

Proposed declaration · `ClassicalFPP.fundamental_chain_boundary_witness`. The Lean proof is outstanding.

Manuscript pp. 8–9. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-3).
