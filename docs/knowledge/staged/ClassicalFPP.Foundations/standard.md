---
id: classical_fpp.standard
title: Normalized induced modules in the compact picture
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_compact_induction
- classical_fpp.compact_section_evaluation
- classical_fpp.parameter_affine
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 6–8, Lemmas 3.6–3.11 and Theorem 3.12
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Central real twists affect the noncompact action. Compact multiplicities in the induced module do
    not determine those of its irreducible quotient.
---

# Normalized induced modules in the compact picture

**Statement.** Let $P=MAN$ be a real parabolic and $\sigma$ tempered. Use the compact-finite module of normalized induction $I_P(\sigma,\nu)$. For a compact type $U$, evaluation at the identity identifies its multiplicity with $\operatorname{Hom}_{K_0\cap M}(U,\sigma)$. Real twists on $A$ leave this compact representation fixed.

**Proof plan.**

1. Identify the inducing datum and the compact realization used in [[node:classical_fpp.result_3_6|Lemma 3.6]]. Apply evaluation on the prescribed compact types and the affine parameter formula for the differentiated action.
2. At each application of [[node:classical_fpp.result_3_10|Lemma 3.10]] and [[node:classical_fpp.result_3_11|Lemma 3.11]], identify the selected tempered summand and the natural sorting maps on the two relevant isotypic spaces.

**Verification required.** An equality of compact multiplicities concerns the induced module. Transfer to the designated irreducible quotient requires the image comparison and regularity on its compact types. Additional normalization calculations are required only where the projected action uses them.

**Direct dependencies.** [[node:classical_fpp.rational_compact_induction|Rational compact induction]], [[node:classical_fpp.compact_section_evaluation|Evaluation on compact sections]], [[node:classical_fpp.parameter_affine|Affine dependence of the compact action]].

Proposed declaration · `ClassicalFPP.normalizedCompactPicture`.
