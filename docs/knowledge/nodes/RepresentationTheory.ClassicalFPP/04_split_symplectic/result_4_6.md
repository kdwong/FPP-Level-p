---
id: classical_fpp.result_4_6
title: Lemma 4.6 — Retaining complete blocks
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_4_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 25, Lemma 4.6
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourPlateauBlocks
  declarations:
  - ClassicalFPP.SectionFour.plateau_complete_content_blocks
  - ClassicalFPP.SectionFour.exists_plateau_normal_form
  - ClassicalFPP.SectionFour.plateau_normal_form
---

# 4.6 — Retaining complete blocks

**Statement.** Suppose every moving line is trivial. Take the maximal plateau of $`p`$ entries $`\kappa_0+1`$ ending at $`P`$, allowing $`p=0`$. Include the $`q`$ negative exterior absolute sites $`X_i=n_0+2r_i+\epsilon_i\leq n_0+2p+1`$ in increasing order, with $`\epsilon_i\in\{0,1\}`$. Put $`m=p-q`$, $`A=m+1`$, $`R=s+q`$. The retained entries form complete blocks. The additional paired contents are $`\gamma_i=r_i-i+(1+\epsilon_i)/2`$, and the unpaired contents are $`1,\ldots,m`$.

**Proof.** Count the smaller sites in (7) for each added pair. The remaining single sites give consecutive integral contents. The first omitted sites have contents strictly greater than the largest retained content, as computed on pp. 25–26. $`\square`$

## Lean verification

The retained interval, paired contents and unpaired contents are proved together.

**Lean.** [`plateau_complete_content_blocks`](../../../../../lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L85) · [`exists_plateau_normal_form`](../../../../../lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L135) · [`plateau_normal_form`](../../../../../lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L126)
