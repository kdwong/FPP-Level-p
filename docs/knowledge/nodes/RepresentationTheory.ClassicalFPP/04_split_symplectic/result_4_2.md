---
id: classical_fpp.result_4_2
title: Lemma 4.2 — Transfer from the complete unitary rows
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.result_4_1
- classical_fpp.symplectic_spectral_gap
- classical_fpp.section_four_proofs
- classical_fpp.section_four_unfolding
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 21, Lemma 4.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourCoarseLemma42
  - ClassicalFPP.SectionFourLemma42Theorem
  declarations:
  - ClassicalFPP.SectionFour.original_lemma42_all_content_levels
  - ClassicalFPP.SectionFour.original_lemma42
---

# 4.2 — Transfer from the complete unitary rows

**Statement.** A change on the positive blocks given by [Theorem 3.1](../../../paper/03.md#L10) or [Theorem 3.2](../../../paper/03.md#L26) which satisfies the compact inequalities in both complete rows of the folded weight gives a bottom-layer type in $`V_\mu\otimes\mathfrak p`$. Moreover $`\mu_i-\mu_{i+1}\geq c_i-c_{i+1}-1`$.

**Proof.** Fold the negative sites into the second row. Compare adjacent contents by (7), including the junction of the two rows. Upon unfolding, the two changes constitute a horizontal strip in the symmetric square or its dual. The full-row inequalities ensure dominance. Apply [Theorem 2.3](../../../paper/02.md#L35). The endpoint checks are on pp. 21–22. $`\square`$

## Lean verification

The comparison is for all content levels with the prescribed full-row inequalities.

**Lean.** [`original_lemma42_all_content_levels`](../../../../../lean/ClassicalFPP/SectionFourCoarseLemma42.lean#L199) · [`original_lemma42`](../../../../../lean/ClassicalFPP/SectionFourLemma42Theorem.lean#L252)
