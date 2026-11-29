---
id: classical_fpp.complexinput
title: The complex-group reduction and its detecting compact types
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.cohom
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 12–13
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Lemma 5.1 constructs a proper realization with strict inequalities, hence in the weakly good range. Theorem
    5.2 also requires ambient tensor occurrence.
---

# The complex-group reduction and its detecting compact types

**Statement.** Use the unitary and classical factor reduction for fully supported complex-group parameters, together with the negative compact types specified by Dong–Wong, §§2–4, in their normalization of the parameter.

**Proof plan.**

1. Relate $(\lambda_L,\lambda_R)$, the selected dominant representative and the compact diagonal group to the algebraic pair of a complex group regarded as real. Match the hypotheses on each residual factor.

**Verification required.** [[node:classical_fpp.result_5_1|Lemma 5.1]] constructs a proper realization with strict inequalities, hence in the weakly good range. [[node:classical_fpp.result_5_2|Theorem 5.2]] also requires ambient tensor occurrence.

**Direct dependencies.** [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.dongWong_complexInputs`. The Lean proof is outstanding.
