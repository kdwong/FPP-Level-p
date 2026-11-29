---
id: classical_fpp.first_level_core
title: Opposite signs on two full isotypic spaces
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.FirstLevel
  declarations:
  - ClassicalFPP.isotypic_eq_bot_of_absent
  - ClassicalFPP.isotypic_le_firstLevel
  - ClassicalFPP.indefinite_firstLevel_of_witnesses
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Lean proves this assertion for the supplied type family, cost and vectors. Its specialization to the compact
    dual, Vogan norm and actual sign witnesses belongs to the subsequent results.
---

# Opposite signs on two full isotypic spaces

**Statement.** For an indexed family of compact representations, a real cost on the indices, and a representation $P$, let the tested subspace be the sum of all minimum-cost occurring types and their tensor neighbours in $P$. A positive vector on a minimum-cost type and a negative vector on one of its neighbours give both signs on this subspace.

**Proof plan.**

1. Take each isotypic space to be the range of ABPTV's multiplicity evaluation. Both isotypic spaces are contained in the defining supremum of submodules. An absent type has zero evaluation range.

**Scope.** Lean proves this assertion for the supplied type family, cost and vectors. Its specialization to the compact dual, Vogan norm and actual sign witnesses belongs to the subsequent results.

Verified declarations in [FirstLevel.lean](https://github.com/kdwong/FPP-Level-p/blob/main/lean/ClassicalFPP/FirstLevel.lean). `ClassicalFPP.isotypic_eq_bot_of_absent`, `ClassicalFPP.isotypic_le_firstLevel`, `ClassicalFPP.indefinite_firstLevel_of_witnesses`.
