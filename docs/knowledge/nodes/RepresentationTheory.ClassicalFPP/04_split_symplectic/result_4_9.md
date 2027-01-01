---
id: classical_fpp.result_4_9
title: Lemma 4.9 — Exchange of a real plane and a line
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.section_four_proofs
- classical_fpp.section_four_plane
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 29, Lemma 4.9
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourPlaneInducedTransition
  - ClassicalFPP.SectionFourPlaneReflectedKnappStein
  - ClassicalFPP.SectionFourPlaneOriginalKnappStein
  - ClassicalFPP.SectionFourPlaneInverseTransposeEquiv
  declarations:
  - ClassicalFPP.SectionFour.RealPlane.real_plane_exchange_transition
  - ClassicalFPP.SectionFour.RealPlane.planeKnappStein_original_reflected_transition_of_lowest_circle
  - ClassicalFPP.SectionFour.RealPlane.planeKnappStein_original_transition_of_lowest_circle
  - ClassicalFPP.SectionFour.RealPlane.exists_planeOriginalInverseTransposeEquiv
---

# 4.9 — Exchange of a real plane and a line

**Statement.** In the exchange of $`D_k|\det|^t`$, $`k\geq2`$, with a character of exponent $`x`$, the transition between the $`\mathrm{SO}(3)`$-types of degrees $`k`$ and $`k+1`$ has $`u=x\pm t`$ and $`\kappa=(k+1)/2`$. The sign depends on the order and orientation of the plane.

**Proof.** The projected compact-picture computation on pp. 29–30 gives the constant $`3/2-(2-k)/2=(k+1)/2`$. Reversing the plane changes the sign of its parameter. Apply [Lemma 3.7](../../../paper/03.md#L90). $`\square`$

## Lean verification

The calculation treats the two orientations with the normalization on the lowest circle. Reflection reverses the plane exponent.

**Assumptions.** [8(a)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators)

**Lean.** [`real_plane_exchange_transition`](../../../../../lean/ClassicalFPP/SectionFourPlaneInducedTransition.lean#L280) · [`planeKnappStein_original_reflected_transition_of_lowest_circle`](../../../../../lean/ClassicalFPP/SectionFourPlaneReflectedKnappStein.lean#L24) · [`planeKnappStein_original_transition_of_lowest_circle`](../../../../../lean/ClassicalFPP/SectionFourPlaneOriginalKnappStein.lean#L32) · [`exists_planeOriginalInverseTransposeEquiv`](../../../../../lean/ClassicalFPP/SectionFourPlaneInverseTransposeEquiv.lean#L24)
