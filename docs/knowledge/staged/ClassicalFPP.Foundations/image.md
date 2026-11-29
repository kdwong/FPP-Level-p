---
id: classical_fpp.image
title: The image of the normalized long intertwiner
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.standard
- classical_fpp.compact
- classical_fpp.image_core
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 4–6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The irreducibility assertion requires the Langlands image theorem. The elementary calculation of the image
    of a compact multiplicity map only supplies the rank identity once this identification is made.
---

# The image of the normalized long intertwiner

**Statement.** Group equal real exponents into their tempered Levi and select an irreducible tempered datum. For parameters strictly positive on the remaining simple directions let $S$ be the corresponding standard module and $A$ its normalized long standard intertwiner to the opposite induced module. There is an isomorphism of $(\mathfrak g,K)$-modules $\operatorname{im}A\simeq J$, the unique irreducible Langlands quotient of $S$. Consequently $[J:\tau]=\operatorname{rank}M_\tau(A)$.

**Proof plan.**

1. Identify the classified quotient with the image in standard order using Knapp, Chapter VII, and Vogan, Representations of Real Reductive Groups. Construct the intertwiners as module maps and verify their normalization, factorization and naturality. Apply exactness of $M_\tau$ to the quotient onto the image. For nonsorted parameters prove the transport on the chosen types by [[node:classical_fpp.result_2_7|Lemma 2.7]].

**Verification required.** The irreducibility assertion requires the Langlands image theorem. The elementary calculation of the image of a compact multiplicity map only supplies the rank identity once this identification is made.

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.image_core|Compact multiplicity in the image of an intertwiner]].

Proposed declaration · `ClassicalFPP.longIntertwiner_langlandsImage`. The Lean proof is outstanding.
