---
id: classical_fpp.gltransfer
title: General linear transfer and tempered irreducibility
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.standard
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 24, 28–30, Lemma 7.5 and Section 9
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The orientation argument requires restriction to the index-two subgroup and selection of its tempered summand.
---

# General linear transfer and tempered irreducibility

**Statement.** For a real or quaternionic general linear group, Vogan’s lowest-type correspondence identifies the signs of the Levi form with those on the corresponding ambient bottom-layer image. For the orientation argument, use the following full-group irreducibility result. For real discrete planes $D_{l_j}$ of lowest circle degrees $l_j\ge2$ and the parabolic $P$ of $\mathrm{GL}(2a,\mathbb R)$ with Levi $\mathrm{GL}(2,\mathbb R)^a$,
$$
\operatorname{Ind}_{P}^{\mathrm{GL}(2a,\mathbb R)}
   (D_{l_1}\boxtimes\cdots\boxtimes D_{l_a})
\quad\text{is irreducible}
$$
for normalized induction. [Vogan, Theorem 17.6](https://doi.org/10.1007/BF01394418)

**Proof plan.**

1. Identify each real or quaternionic factor, its central translation and the compact types in [Proposition 10.2(b)](https://doi.org/10.1007/BF01394418) of Vogan, The unitary dual of GL(n) over an archimedean field. For the orientation argument in [[node:classical_fpp.result_7_5|Lemma 7.5]], verify the hypotheses on the full general linear group before restricting to the orientation subgroup.

**Verification required.** The index-two restriction and the choice of its summand are additional assertions of [[node:classical_fpp.result_7_5|Lemma 7.5]].

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.vogan_glInputs`. The Lean proof is outstanding.
