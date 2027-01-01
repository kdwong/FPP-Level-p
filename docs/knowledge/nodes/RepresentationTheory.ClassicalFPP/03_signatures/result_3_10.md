---
id: classical_fpp.result_3_10
title: Lemma 3.10 — Selection at a singular parameter
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.compact
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 17, Lemma 3.10
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Lemma310
  - ClassicalFPP.SectionThreeSelection
  - ClassicalFPP.SectionThreeIntegralNaturality
  declarations:
  - ClassicalFPP.SectionThree.lemma310
  - ClassicalFPP.SectionThree.selected_tempered_index_fixed
  - ClassicalFPP.SectionThree.meromorphic_naturality_of_convergent_integrals
---

# 3.10 — Selection at a singular parameter

**Statement.** Let $`S=I(T)`$ be normalized induction with $`T`$ a tempered induction and the remaining factors fixed. If $`[S:U]=1`$, exactly one irreducible summand of $`T`$, counted with multiplicity, induces to a module containing $`U`$. Real twists on the other factors preserve the choice.

**Proof.** Additivity gives a sum of nonnegative multiplicities equal to one. The compact restrictions of the summands do not change under the real twists. Naturality of the standard integral on the selected summand holds first in the region of convergence and then by meromorphic continuation. $`\square`$

## Lean verification

Selection and naturality on a given tempered decomposition are separate assertions.

**Lean.** [`lemma310`](../../../../../lean/AlgebraicFPP/Lemma310.lean#L65) · [`selected_tempered_index_fixed`](../../../../../lean/ClassicalFPP/SectionThreeSelection.lean#L13) · [`meromorphic_naturality_of_convergent_integrals`](../../../../../lean/ClassicalFPP/SectionThreeIntegralNaturality.lean#L44)
