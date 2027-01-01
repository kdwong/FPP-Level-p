---
id: classical_fpp.result_4_4
title: Lemma 4.4 — The central datum
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_4_1
- classical_fpp.result_4_2
- classical_fpp.result_4_3
- classical_fpp.section_four_proofs
- classical_fpp.section_four_central_contents
- classical_fpp.external_discrete_series_induction
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 23, Lemma 4.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourLemma44Theorem
  declarations:
  - ClassicalFPP.SectionFour.original_lemma44
---

# 4.4 — The central datum

**Statement.** Put $`P=\#\{c_i>1/2\}`$, $`Q=\#\{c_i<-1/2\}`$, $`n_0=n-P-Q`$ and $`\kappa_0=P-Q`$. Subtract $`\kappa_0`$ from the middle $`n_0`$ entries to obtain $`\mu^0`$. After dualizing if necessary,
```math
\mu^0=(1^{s+j},0^b,(-1)^s),\qquad
\mu_P\geq\kappa_0+1\ (P>0),\qquad
\mu_{n-Q+1}\leq\kappa_0-1\ (Q>0).
```
Before real twists the data are $`s`$ copies of the real general linear discrete series $`D_2`$ of lowest circle degree two, $`j`$ sign characters and $`b`$ trivial characters.

**Proof.** Each exterior coordinate contributes its sign to the middle shift. Formula (7) then identifies the retained pairs and the unpaired lines. Apply the lowest-type classification with these complete blocks, as on p. 23. $`\square`$

## Lean verification

The inequalities on the two exterior rows hold after the indicated duality. The classification of the fine and discrete data identifies the central inducing representation.

**Assumptions.** [6(a)](../../../paper/admissions.md#6-fine-types-and-ordinary-induction)

**Lean.** [`original_lemma44`](../../../../../lean/ClassicalFPP/SectionFourLemma44Theorem.lean#L54)
