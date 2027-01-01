---
id: classical_fpp.result_4_7
title: Lemma 4.7 — Lowest type and restriction of its neighbours
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_4_4
- classical_fpp.result_4_6
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 27, Lemma 4.7
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourLemma47OriginalMultiplicity
  - ClassicalFPP.SectionFourLemma47Formalization
  - ClassicalFPP.SectionFourLemma47
  - ClassicalFPP.SectionFourLemma47RankZero
  declarations:
  - ClassicalFPP.SectionFour.lemma47_original_multiplicity
  - ClassicalFPP.SectionFour.lemma47_zero_no_upper_neighbours
  - ClassicalFPP.SectionFour.lemma47_positive_rank
  - ClassicalFPP.SectionFour.lemma47_enlarged_data
  - ClassicalFPP.SectionFour.lemma47SplitStandardModule_zero_finrank
---

# 4.7 — Lowest type and restriction of its neighbours

**Statement.** Put $`k_1=\cdots=k_s=2`$, $`k_{s+i}=2\gamma_i+1`$ and $`N=m+2R+j+b`$. For the induction $`S(v)`$ of (10) on p. 26 put
```math
\eta=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R),\qquad
T^+=\{\tau:V_\tau\subset V_\eta\otimes\mathrm{Sym}^2\mathbb C^N,\ \tau_1\leq A+1\}.
```
Then $`V_\eta`$ is lowest and occurs once. For $`\tau\in T^+`$ each contributing inducing weight differs from that for $`V_\eta`$ by one of
```math
(A,A-k_i)\mapsto(A+1,A-k_i+1),\qquad A-1\mapsto A+1,
```
on a plane or on a line of parity $`A-1`$, respectively.

**Proof.** Restrict to the plane circles, the real line characters and the compact group of the holomorphic discrete series $`H_m`$ with lowest type $`\det^A`$ ($`H_0=1`$). The trace and the plane differences force the lowest weight. Distributing two additional boxes under the bound $`\tau_1\leq A+1`$ gives precisely the two changes above. See pp. 27–28. $`\square`$

## Lean verification

The restriction calculation records lowest occurrence and the alternative for the contributing weights of a neighbouring type.

**Lean.** [`lemma47_original_multiplicity`](../../../../../lean/ClassicalFPP/SectionFourLemma47OriginalMultiplicity.lean#L71) · [`lemma47_zero_no_upper_neighbours`](../../../../../lean/ClassicalFPP/SectionFourLemma47Formalization.lean#L53) · [`lemma47_positive_rank`](../../../../../lean/ClassicalFPP/SectionFourLemma47Formalization.lean#L93) · [`lemma47_enlarged_data`](../../../../../lean/ClassicalFPP/SectionFourLemma47.lean#L246) · [`lemma47SplitStandardModule_zero_finrank`](../../../../../lean/ClassicalFPP/SectionFourLemma47RankZero.lean#L69)
