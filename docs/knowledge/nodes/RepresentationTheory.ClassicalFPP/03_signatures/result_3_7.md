---
id: classical_fpp.result_3_7
title: Lemma 3.7 — The multiplicity-one scalar
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 16, Lemma 3.7
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Lemma37
  - ClassicalFPP.CompactTransition
  - ClassicalFPP.SectionThreeTransition
  declarations:
  - ClassicalFPP.SectionThree.lemma37
  - ClassicalFPP.compact_transition_meromorphic
  - ClassicalFPP.SectionThree.transition_of_projected_actions
---

# 3.7 — The multiplicity-one scalar

**Statement.** Suppose $`U,\tau`$ occur once in $`S`$. On the $`\tau`$-isotypic component of $`\mathfrak p\otimes U`$, suppose the $`\mathfrak m`$-term of [Lemma 3.6](../../../paper/03.md#L73) vanishes and the constant and parameter terms equal $`\kappa\Phi`$ and $`u\Phi`$ for a fixed nonzero $`\Phi`$. The opposite-parabolic operator normalized on $`U`$ has meromorphic scalar $`(u-\kappa)/(u+\kappa)`$ on $`\tau`$.

**Proof.** Intertwining the two projected actions gives $`(u+\kappa)a_\tau=u-\kappa`$. Division where the denominator is nonzero and meromorphic continuation give the assertion. $`\square`$

## Lean verification

At a particular parameter one still checks regularity and injectivity after cancellation.

**Lean.** [`lemma37`](../../../../../lean/AlgebraicFPP/Lemma37.lean#L21) · [`compact_transition_meromorphic`](../../../../../lean/ClassicalFPP/CompactTransition.lean#L67) · [`transition_of_projected_actions`](../../../../../lean/ClassicalFPP/SectionThreeTransition.lean#L9)
