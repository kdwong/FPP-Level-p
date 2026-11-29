---
id: classical_fpp.gltransfer
title: General linear transfer and tempered irreducibility
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.standard
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 10–12, 31–34
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The index-two restriction and the choice of its summand are additional assertions of Lemma 9.5.
---

# General linear transfer and tempered irreducibility

**Statement.** Use Vogan's description of the lowest-type correspondence for the real and quaternionic general linear groups and its signature comparison for the specified compact types. Also use the irreducibility of the full general linear tempered induction under the hypotheses of Vogan's [Theorem 17.6](https://doi.org/10.1007/BF01394418).

**Proof plan.**

1. Identify each real or quaternionic factor, its central translation and the compact types in [Proposition 10.2(b)](https://doi.org/10.1007/BF01394418) of Vogan, The unitary dual of GL(n) over an archimedean field. For §9.5 verify the hypotheses on the full general linear group before restricting to the orientation subgroup.

**Verification required.** The index-two restriction and the choice of its summand are additional assertions of [[node:classical_fpp.result_9_5|Lemma 9.5]].

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.vogan_glInputs`. The Lean proof is outstanding.
