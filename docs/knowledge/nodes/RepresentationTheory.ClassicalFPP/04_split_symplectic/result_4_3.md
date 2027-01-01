---
id: classical_fpp.result_4_3
title: Proposition 4.3 — A moving real line
kind: proposition
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_2
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_4_2
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 22, Proposition 4.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourProposition43Theorem
  - AlgebraicFPP.Symplectic.SplitUniformUnitary
  declarations:
  - ClassicalFPP.SectionFour.original_proposition43
  - ClassicalFPP.SectionFour.split_unitary_of_realizations
---

# 4.3 — A moving real line

**Statement.** Under the hypotheses above every positive block of $`C`$ has absolute spectrum at most $`\ell`$, and some real line of the zero block has exponent of absolute value at least $`h`$.

**Proof.** Apply [Lemma 4.2](../../../paper/04.md#L22) and [Lemma 3.3](../../../paper/03.md#L43). If no such line existed, the chains above the gap would form a nonempty initial segment by their block means. By [Lemma 3.4](../../../paper/03.md#L53) this would give good-range induction. The nilradical contains a long root even if the residual factor is empty. $`\square`$

## Lean verification

The proof uses the fine parameter at zero and excludes proper good-range induction. The unitary witnesses on each occupied positive content are obtained from the standard realizations of §3.

**Assumptions.** [2](../../../paper/admissions.md#2-the-good-range) · [6(a)](../../../paper/admissions.md#6-fine-types-and-ordinary-induction)

**Lean.** [`original_proposition43`](../../../../../lean/ClassicalFPP/SectionFourProposition43Theorem.lean#L256) · [`split_unitary_of_realizations`](../../../../../lean/AlgebraicFPP/Symplectic/SplitUniformUnitary.lean#L47)
