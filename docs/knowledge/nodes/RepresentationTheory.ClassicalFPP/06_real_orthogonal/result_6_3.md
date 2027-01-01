---
id: classical_fpp.result_6_3
title: Lemma 6.3 — The integral residual datum (application to Theorem 1.1)
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_6_1
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 40, Lemma 6.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSixLemma63
  - ClassicalFPP.SectionSixCompactReciprocity
  - AlgebraicFPP.IntegralSeriesFromParameter
  declarations:
  - ClassicalFPP.SectionSix.lemma63_coordinates
  - ClassicalFPP.SectionSix.lemma63_multiplicity
  - ClassicalFPP.OrdinaryGrading.OrthogonalAxes.LineAxes.series_from_parameter
---

# 6.3 — The integral residual datum

**Statement in the manuscript.** Let the integral rows have zero tails of lengths $`u,v`$, ordered so $`2u+\epsilon\geq2v+\delta`$. Retain the $`u`$ zeros and the $`s`$ second-row sites at most $`2u+\epsilon-1`$. Put $`c=2s+\delta`$, $`d=2u+\epsilon-c`$, $`\sigma=|\epsilon-\delta|`$. The sites form complete blocks with group $`\mathrm{SO}_0(c+d,c)`$, zero shift and lowest type
```math
U=\mathbf1\boxtimes V_\lambda,\qquad
\lambda=(l_1,\ldots,l_r,1^j,0^{s-r-j}),\qquad d+1\geq l_1\geq\cdots\geq l_r\geq2.
```
The data are $`D_{l_a}|\det|^{y_a}`$, $`1\leq a\leq r`$, and $`f=c-2r`$ lines of which $`j`$ are odd, with trivial $`\mathrm{SO}(d)`$ factor. The fixed compact coordinates are $`\sigma/2,\sigma/2+1,\ldots,d/2-1`$. If $`f>0`$, the induced module contains $`U`$ once.

**Proof.** The site count and the cancellation of the exterior shift give the first assertions. The restriction of the orthogonal tensors to the plane circles and line characters gives the indicated compact support. The multiplicity calculation for $`f>0`$ is on pp. 41–42. $`\square`$

## Application in Lean

The retained sites have zero shift. When at least one line occurs, compact reciprocity gives multiplicity one. The ordinary parameter gives the initial quotient and the extremal functional. To construct the series one also uses the Cartan involution criterion and the normalized operators on the flag.

**Assumptions.** [5](../../../paper/admissions.md#5-the-cartan-involution) · [7(a)](../../../paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(c)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators) · [11](../../../paper/admissions.md#11-unitary-induction-on-a-face)

**Lean.** [`lemma63_coordinates`](../../../../../lean/ClassicalFPP/SectionSixLemma63.lean#L75) · [`lemma63_multiplicity`](../../../../../lean/ClassicalFPP/SectionSixCompactReciprocity.lean#L91) · [`series_from_parameter`](../../../../../lean/AlgebraicFPP/IntegralSeriesFromParameter.lean#L66)
