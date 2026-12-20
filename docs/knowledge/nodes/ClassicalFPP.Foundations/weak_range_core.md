---
id: classical_fpp.weak_range_core
title: Passage from good range to weakly good range
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 2–4, Theorem 1.1 and the range inequalities following Theorem 2.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.WeaklyGoodRange
  declarations:
  - ClassicalFPP.InWeaklyGoodRange
  - ClassicalFPP.inWeaklyGoodRange_of_goodRange
  - ClassicalFPP.not_exists_goodRange_of_not_exists_weaklyGoodRange
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The Lean results apply to supplied real pairings and realization data. Their specialization uses the nilradical
    roots and the actual normalized induced module.
---

# Passage from good range to weakly good range

**Statement.** For a family of real shifted root pairings, strict positivity of every pairing implies nonnegativity of every pairing. On any collection of proper realizations of a fixed module, absence of a realization satisfying the nonnegative inequalities therefore implies absence of one satisfying the strict inequalities.

**Proof plan.**

1. Apply $a>0\Rightarrow a\ge0$ to each root. A strictly positive realization then provides a weakly good realization with exactly the same parabolic, Levi datum and isomorphism.

**Scope.** The Lean results apply to supplied real pairings and realization data. Their specialization uses the nilradical roots and the actual normalized induced module.

Verified declarations in [WeaklyGoodRange.lean](https://github.com/kdwong/FPP-Level-p/blob/main/lean/ClassicalFPP/WeaklyGoodRange.lean). `ClassicalFPP.InWeaklyGoodRange`, `ClassicalFPP.inWeaklyGoodRange_of_goodRange`, `ClassicalFPP.not_exists_goodRange_of_not_exists_weaklyGoodRange`.
