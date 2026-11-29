---
id: classical_fpp.result_9_2
title: Proposition 9.2 — Reduction to the exposed half-integral wall
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_8_1
- classical_fpp.result_9_1
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_5
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.bottom
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 29–30, Proposition 9.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Prove the residual-to-ambient tensor occurrence when a compact row has dimension one, and treat the odd
    split torus of exponent zero separately.
---

# Reduction to the exposed half-integral wall

**Statement.** For a genuine irreducible Hermitian module with real infinitesimal character outside the fundamental parallelepiped and without a proper weakly good realization, first-level indefiniteness holds except possibly, up to interchanging the rows, in signature $(2P,2Q+1)$ with all contents positive, all consecutive absolute gaps at most one, least absolute coordinate $1/2<h\le1$, and a permitted lowest type ending in $1/2$ on the odd row.

**Proof plan.**

1. Count terminal half-strings of lengths $u,v$. In mixed parity the residual signatures are $(2v+2,2v+1)$ if $u>v$ and $(2u,2u+1)$ if $0<u\le v$. In equal parity retain matching tails of length $\min(u,v)$, with the extra real coordinate in odd–odd signature. Use 9.1 on a nonempty residual factor.
2. Lowering the last even $1/2$ is allowed. Treat a terminal odd $1/2$ at a single site $3/2$ by the inward direction or an odd increase. At a positive double site use the rectangular directions and, if required, the neighboring balanced block. Apply gap separation to all other chains. Each proper realization in the good range is also a proper weakly good realization of the same module.

**Verification required.** Prove the residual-to-ambient tensor occurrence when a compact row has dimension one, and treat the odd split torus of exponent zero separately.

**Direct dependencies.** [[node:classical_fpp.result_8_1|Lemma 8.1]], [[node:classical_fpp.result_9_1|Lemma 9.1]], [[node:classical_fpp.result_3_2|Lemma 3.2]], [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.spinReductionToExposedOddWall`. The Lean proof is outstanding.

Manuscript pp. 29–30. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-2).
