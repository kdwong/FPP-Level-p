---
id: classical_fpp.compactcase
title: The compact classical case
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.cohom
- classical_fpp.roots
- classical_fpp.classical
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 38
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The hypothesis excluding proper good-range induction is therefore empty in this case.
---

# The compact classical case

**Statement.** For a compact connected group of positive semisimple rank every irreducible module of highest weight $\mu$ is cohomologically induced from the Cartan of a proper Borel in the good range.

**Proof plan.**

1. Realize the module by compact Borel–Weil in the chosen normalized derived-functor convention. The shifted parameter is $\mu+\rho$, which pairs strictly positively with every positive coroot. Verify the inducing character in the weight lattice of the chosen group.

**Verification required.** The hypothesis excluding proper good-range induction is therefore empty in this case.

**Direct dependencies.** [[node:classical_fpp.cohom|Normalized cohomological induction and the good range]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]].

Proposed declaration · `ClassicalFPP.compact_hasProperGoodRange`. The Lean proof is outstanding.
