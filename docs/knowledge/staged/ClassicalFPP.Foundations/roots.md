---
id: classical_fpp.roots
title: The classical root inequalities
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2–3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Reuse the coordinate root sets of ABPTV and its type $B$ inequalities. Verify the root lengths, real form
    and coroot convention for each application.
---

# The classical root inequalities

**Statement.** Fix a positive system of the full complex root system with simple roots $\Pi$. For a real dominant weight $\Lambda$, put $\Lambda\in\mathrm{FPP}$ if $\langle\Lambda,\alpha^\vee\rangle\le1$ for all $\alpha\in\Pi$. Fix compatible compact roots and the invariant norm on compact weights.

**Proof plan.**

1. Identify the simple pairings with adjacent signed differences in type $A$ and differences of ordered absolute coordinates in types $B,C,D$. The terminal maxima in these latter types are $2a_n$, $a_n$, and $a_{n-1}+a_n$, respectively. In type $D$ use both signed fork pairings. Treat the actual ranks of the simple factors and both components of a complexification when necessary.

**Verification required.** Reuse the coordinate root sets of ABPTV and its type $B$ inequalities. Verify the root lengths, real form and coroot convention for each application.

Proposed declaration · `ClassicalFPP.OutsideFPP`. The Lean proof is outstanding.
