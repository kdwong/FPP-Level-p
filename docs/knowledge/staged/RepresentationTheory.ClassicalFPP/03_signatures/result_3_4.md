---
id: classical_fpp.result_3_4
title: Lemma 3.4 — Good range for an initial segment
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.weakly_good_def
- classical_fpp.weak_range_core
- classical_fpp.cohom
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 15, Lemma 3.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeClassicalRange
  - ClassicalFPP.SectionThreeTypeARange
  - ClassicalFPP.SectionThreeSelectedRealization
  declarations:
  - ClassicalFPP.SectionThree.separated_classical_parabolic_good_range
  - ClassicalFPP.SectionThree.separated_typeA_parabolic_good_range
  - ClassicalFPP.SectionThree.separated_classical_realization_of_theorem23
  - ClassicalFPP.SectionThree.separated_typeA_realization_of_theorem23
---

# 3.4 — Good range for an initial segment

**Statement.** Let $I$ be a nonempty initial segment of positive blocks. If $\lambda_i\geq h>0$ on $I$ and $|\lambda_j|\leq\ell<h$ off $I$, the parabolic with one unitary factor on $I$ and the remaining classical factor on its complement is in the good range.

**Proof.** Mixed pairings are bounded below by $h-\ell>0$. Sums of two coordinates in $I$ and the individual coordinates there are positive. These include all the nilradical coroot tests, with positive factors according to root length. $\square$

## Lean verification

The inequalities are established in classical coordinates. To identify the selected constituent with the entire induced module one also uses good-range irreducibility.

[`separated_classical_parabolic_good_range`](../../../../../lean/ClassicalFPP/SectionThreeClassicalRange.lean#L122) · [`separated_typeA_parabolic_good_range`](../../../../../lean/ClassicalFPP/SectionThreeTypeARange.lean#L82) · [`separated_classical_realization_of_theorem23`](../../../../../lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L36) · [`separated_typeA_realization_of_theorem23`](../../../../../lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L48)
