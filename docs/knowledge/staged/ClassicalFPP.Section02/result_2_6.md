---
id: classical_fpp.result_2_6
title: Lemma 2.6 — Selection of a tempered summand
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.compact
- classical_fpp.standard
- classical_fpp.image
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 5, Lemma 2.6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: When a Weyl permutation identifies two different inducing presentations, record the induced correspondence
    of summands. In particular existence of a multiplicity-one source alone does not prove regularity of a sorting
    operator.
---

# Selection of a tempered summand

**Statement.** Let a compact-picture induction $S$ contain a specified lowest compact type $U$ once. Decompose the induction on the equal-exponent face, after removal of its common twist, into irreducible tempered summands. Exactly one summand contributes $U$ after the remaining induction, and it contributes $U$ once. For fixed wall data this choice persists under variation of the other real twists. Natural parabolic intertwiners respect the resulting induced summands.

**Proof plan.**

1. Use finite semisimple decomposition of unitary tempered induction. Restriction to $K$ and induction distribute over this sum. The compact multiplicities are nonnegative integers summing to one.
2. Use independence of the compact restriction from twists on the other split factors. Apply naturality to the inclusions and projections of the tempered decomposition; check the same identity after continuation or regular specialization.

**Verification required.** When a Weyl permutation identifies two different inducing presentations, record the induced correspondence of summands. In particular existence of a multiplicity-one source alone does not prove regularity of a sorting operator.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.image|The image of the normalized long intertwiner]].

Proposed declaration · `ClassicalFPP.unique_tempered_summand_of_multiplicity_one`. The Lean proof is outstanding.

Manuscript pp. 5. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-6).
