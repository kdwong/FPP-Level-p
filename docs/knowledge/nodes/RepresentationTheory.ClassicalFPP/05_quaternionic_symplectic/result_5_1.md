---
id: classical_fpp.result_5_1
title: Lemma 5.1 — Contents and transfer
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.section_five_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 31, Lemma 5.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveQuaternionicLemma51
  declarations:
  - ClassicalFPP.SectionFive.original_lemma51_all_ranks
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# 5.1 — Contents and transfer

**Statement.** For a site $B$ write $n_<(B)$ for the number of strictly smaller sites with multiplicity and $t(B)$ for its multiplicity minus one. Then
```math
c(B)=B-1-n_<(B)-t(B)/2\geq1/2.
```
The changes in [Theorem 3.2](../../../paper/03.md#L26) on blocks of content greater than one give bottom-layer types at level $\mathfrak p$ when the two full rows satisfy the compact inequalities.

**Proof.** Order the two rows together and average at repeated sites. Each row has spacing at least two. A terminal zero in a highest weight gives site two, of content $1/2$ or $1$. Thus the prescribed decrease cannot pass below zero. The two defining representations are minuscule. Their tensor rules and [Theorem 2.3](../../../paper/02.md#L35) give the transfer. $\square$

## Lean verification

The content estimate and transfer are recorded for the original dominant rows, including the endpoint inequalities.

[`original_lemma51_all_ranks`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicLemma51.lean#L101)
