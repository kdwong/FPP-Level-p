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
- classical_fpp.lorentz_root_space
- classical_fpp.normalized_principal_series
- classical_fpp.spin_compact_transition
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 6, 20–24, Lemmas 3.6–3.9, 7.1 and 7.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: A Casimir difference determines a coefficient only after the projected first-order action on the prescribed compact types
    has been verified. For a genuine Hermitian sign the fixed Weyl identification matters.
---

# Rank-one normalized transitions

**Assumed input.** Normalized standard intertwiners factor along reduced Weyl expressions as in ABPTV (13.12), with each inducing datum and parameter transformed by the preceding reflections. This identity and its induced compact multiplicity identity are recorded in the [assumption register](../../paper/admissions.md). The projected differential, regular specialization, and the required injectivity remain separate assertions.

**Statement.** On a rank-one induced family fix opposite-parameter identifications, the normalization on the source compact type, and the projected action between two compact types. Intertwining the two actions gives a relation between their finite multiplicity maps. On a multiplicity-one transition this is a scalar relation.

**Proof plan.**

1. Derive the projected action and the multiplication map on the inducing fiber. For each use specify both parameter signs, all local copies contributing to the detecting type, and the value or regular limit at equality.

**Verification required.** The rank-one orthogonal brackets, root multiplicity, and half-sum are checked. Finite-fibre principal series retain this normalization and carry the existing ambient differentiated action. The complete compact half-spin end map and the negative sign conditional on its opposite-parameter intertwining relation are checked. The projected first-order action identity of [[node:classical_fpp.result_3_6|Lemma 3.6]], the actual opposite-parameter relation, and the fixed Weyl identification remain necessary.

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.compact|Exact compact multiplicities]].

Proposed declaration · `ClassicalFPP.rankOneCompactTransition`. The Lean proof is outstanding.
