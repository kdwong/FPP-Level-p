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
- classical_fpp.parameter_haar_duality
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 7–8, Lemma 3.11 and Theorem 3.12
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The irreducibility assertion requires the Langlands image theorem. The elementary calculation of
    the image of a compact multiplicity map only supplies the rank identity once this identification is made.
---

# The image of the normalized long intertwiner

**Assumed input.** The Langlands image theorem below is accepted as an external assumption; see the [assumption register](../../paper/admissions.md). Its use must retain the independently defined quotient and the selected tempered datum. The compact multiplicity equivalence is a separately proved algebraic result.

**Statement.** Group equal real exponents into their tempered Levi and select an irreducible tempered datum. For parameters strictly positive on the remaining simple directions let $S$ be the corresponding standard module and $A$ its normalized long standard intertwiner to the opposite induced module. There is an isomorphism of $(\mathfrak g,K)$-modules $\operatorname{im}A\simeq J$, the unique irreducible Langlands quotient of $S$. Consequently $[J:\tau]=\operatorname{rank}M_\tau(A)$.

**Proof plan.**

1. Apply the assumed Langlands image theorem to the actual normalized standard intertwiner and selected tempered datum. Use the assumed ABPTV factorization with the prescribed intermediate inducing data. Verify the remaining normalization identifications and naturality, and apply exactness of $M_\tau$ to the quotient onto the image. For nonsorted parameters prove the transport on the chosen types by [[node:classical_fpp.result_3_11|Lemma 3.11]].

**Verification required.** The opposite-parameter Haar pairing, its mixed infinitesimal invariance and its separation for a positive inducing form are proved for arbitrary algebraic Levi fibres under the stated geometric hypotheses. Identification of the actual long intertwiner target with the specified opposite-parameter realization and Hermitian normalization remain required. The irreducibility assertion requires the Langlands image theorem. The elementary calculation of the image of a compact multiplicity map only supplies the rank identity once this identification is made.

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.image_core|Compact multiplicity in the image of an intertwiner]].

Proposed declaration · `ClassicalFPP.longIntertwiner_langlandsImage`. This representation-theoretic theorem is retained as an external assumption and is not counted as proved in Lean.
