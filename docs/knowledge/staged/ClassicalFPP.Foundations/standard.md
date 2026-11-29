---
id: classical_fpp.standard
title: Normalized induced modules in the compact picture
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.character
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 3–6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Central real twists affect the noncompact action. Compact multiplicities in the induced module do not determine
    those of its irreducible quotient.
---

# Normalized induced modules in the compact picture

**Statement.** Let $P=MAN$ be a real parabolic and $\sigma$ tempered. Use the compact-finite module of normalized induction $I_P(\sigma,\nu)$. For a compact type $U$, evaluation at the identity identifies its multiplicity with $\operatorname{Hom}_{K_0\cap M}(U,\sigma)$. Real twists on $A$ leave this compact representation fixed.

**Proof plan.**

1. Construct the rational compact module by these finite multiplicity spaces, identify the $\mathfrak g$-action with the compact-picture action, and prove bracket relations, transitivity, functoriality and compatibility with the classified standard module. Supply the finite decomposition of the zero-exponent tempered induction.

**Verification required.** Central real twists affect the noncompact action. Compact multiplicities in the induced module do not determine those of its irreducible quotient.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.character|Real infinitesimal character]].

Proposed declaration · `ClassicalFPP.StandardModule`. The Lean proof is outstanding.
