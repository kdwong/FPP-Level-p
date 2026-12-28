---
id: classical_fpp.result_4_1
title: Lemma 4.1 — Signed contents
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 21, Lemma 4.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourContents
  declarations:
  - ClassicalFPP.SectionFour.compactParameter_iff_signedContent
  - ClassicalFPP.SectionFour.existsUnique_compactParameter
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# 4.1 — Signed contents

**Statement.** Let $N_<(B)$ count the sites $|y_j|<B$ and let $t(B)$ be the multiplicity of $B$ minus one. The coordinates of $\lambda_a(\mu)$ are
$$
\tag{7}
c_i=\operatorname{sgn}(y_i)\max\{0,g(|y_i|)\},\qquad
g(B)=B-1-N_<(B)-t(B)/2.
$$

**Proof.** Sort the absolute sites decreasingly and subtract $(n,\ldots,1)$. The distance between entries two places apart is at least two. Averaging the two entries at each repeated site and truncating below zero therefore gives the chamber projection. Restore the original signs. $\square$

## Lean verification

The projection formula includes repeated sites, zero sites and the uniqueness of the projected weight.

[`compactParameter_iff_signedContent`](../../../../../lean/ClassicalFPP/SectionFourContents.lean#L62) · [`existsUnique_compactParameter`](../../../../../lean/ClassicalFPP/SectionFourContents.lean#L123)
