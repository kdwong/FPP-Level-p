---
id: classical_fpp.result_3_4
title: Lemma 3.4 — Good range for a separated initial segment
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_3
- classical_fpp.weakly_good_def
- classical_fpp.weak_range_core
- classical_fpp.cohom
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 9, Lemma 3.4
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Lean proves the good-range inequalities in the specified classical coordinates. Theorem 2.3 supplies
    the selected Levi module and the ambient subquotient. The external good-range irreducibility assertion
    gives the isomorphism with normalized induction.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeClassicalRange
  - ClassicalFPP.SectionThreeTypeARange
  - ClassicalFPP.BottomLayerApplications
  - ClassicalFPP.SectionThreeSelectedRealization
  declarations:
  - ClassicalFPP.SectionThree.separated_classical_parabolic_good_range
  - ClassicalFPP.SectionThree.separated_typeA_parabolic_good_range
  - ClassicalFPP.SectionThree.separated_classical_realization_of_theorem23
  - ClassicalFPP.SectionThree.separated_typeA_realization_of_theorem23
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Good range for a separated initial segment

**Statement.** Suppose a nonempty initial segment of positive blocks has signed coordinates at least $h>0$, while all other coordinates have absolute value at most $\ell<h$. The Levi with one unitary factor on the segment is in the good range.

**Proof.**

1. Let $I$ be the initial segment. For $i,i'\in I$, $i\ne i'$, and $j\notin I$, $$\lambda_i\pm\lambda_j\ge h-\ell>0,\qquad \lambda_i+\lambda_{i'}\ge2h>0.$$ The additional off-Levi pairings are $2\lambda_i>0$ in type $B$ and $\lambda_i>0$ in type $C$.
2. Use induction in stages and good-range irreducibility to identify the induced module with $X$. Check the nilradical is nonzero wherever properness is invoked, then weaken the strict inequalities. $\square$

**Scope.** Lean proves the good-range inequalities in the specified classical coordinates. Theorem 2.3 supplies the selected Levi module and the ambient subquotient. The external good-range irreducibility assertion gives the isomorphism with normalized induction.

**Existing declarations.** `ClassicalFPP.inWeaklyGoodRange_of_goodRange`, `ClassicalFPP.SectionThree.separated_classical_parabolic_good_range`, `ClassicalFPP.SectionThree.separated_typeA_parabolic_good_range`, `ClassicalFPP.SectionThree.separated_classical_realization_of_theorem23`, `ClassicalFPP.SectionThree.separated_typeA_realization_of_theorem23`, `ClassicalFPP.SectionThree.proper_good_range_realization_of_selected_subquotient`.

**Direct dependencies.** [[node:classical_fpp.result_2_3|Theorem 2.3]], [[node:classical_fpp.weakly_good_def|The proper weakly good realization predicate]], [[node:classical_fpp.weak_range_core|Passage from good range to weakly good range]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 9](../../../../paper/FPP_Classical_Revised.pdf#page=9) · [TeX source, line 376](../../../../paper/FPP_Classical_Revised.tex#L376).
