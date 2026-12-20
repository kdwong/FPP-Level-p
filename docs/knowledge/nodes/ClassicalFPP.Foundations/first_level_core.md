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
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1, the sum of full lowest and first-level isotypic spaces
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

**Statement.** For an indexed family of compact types $V_\tau$, let $X[\tau]$ denote the corresponding isotypic subspace, and let $L$ consist of the occurring types that minimize the chosen real function on the indices. For a compact representation $P$ put
$$
X_{\le P}=\sum_{\mu\in L}\left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes P}X[\tau]\right).
$$
If $\mu\in L$, $V_\tau\subset V_\mu\otimes P$, and a Hermitian form $h$ satisfies $h(u,u)>0>h(w,w)$ for some $u\in X[\mu]$, $w\in X[\tau]$, then $h|_{X_{\le P}}$ is indefinite.

**Proof plan.**

1. Take each isotypic space to be the range of ABPTV's multiplicity evaluation. Both isotypic spaces are contained in the defining supremum of submodules. An absent type has zero evaluation range.

**Scope.** Lean proves this assertion for the supplied type family, cost and vectors. Its specialization to the compact dual, Vogan norm and actual sign witnesses belongs to the subsequent results.

Verified declarations in [FirstLevel.lean](https://github.com/kdwong/FPP-Level-p/blob/main/lean/ClassicalFPP/FirstLevel.lean). `ClassicalFPP.isotypic_eq_bot_of_absent`, `ClassicalFPP.isotypic_le_firstLevel`, `ClassicalFPP.indefinite_firstLevel_of_witnesses`.
