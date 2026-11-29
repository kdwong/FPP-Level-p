---
id: classical_fpp.rankone
title: Rank-one normalized transitions
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.standard
- classical_fpp.compact
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 3–5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: A Casimir difference determines a coefficient only after the projected first-order action identity of Lemma
    2.5 has been verified. For a genuine Hermitian sign the fixed Weyl identification matters.
---

# Rank-one normalized transitions

**Statement.** On a rank-one induced family fix opposite-parameter identifications, the normalization on the source compact type, and the projected action between two compact types. Intertwining the two actions gives a relation between their finite multiplicity maps. On a multiplicity-one transition this is a scalar relation.

**Proof plan.**

1. Derive the projected action and the multiplication map on the inducing fiber. For each use specify both parameter signs, all local copies contributing to the detecting type, and the value or regular limit at equality.

**Verification required.** A Casimir difference determines a coefficient only after the projected first-order action identity of [[node:classical_fpp.result_2_5|Lemma 2.5]] has been verified. For a genuine Hermitian sign the fixed Weyl identification matters.

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.compact|Exact compact multiplicities]].

Proposed declaration · `ClassicalFPP.rankOneCompactTransition`. The Lean proof is outstanding.
