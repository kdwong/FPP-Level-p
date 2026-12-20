---
id: classical_fpp.result_4_9
title: Lemma 4.9 — Exchange of a real plane and a real line
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.section_four_proofs
- classical_fpp.section_four_plane
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 15, Lemma 4.9
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Both orientations $u=x-t$ and $u=x+t$ are checked for every original irreducible plane Harish--Chandra
    module with least absolute circle weight $k\geq2$. The inverse-transpose equivalence respects the full
    $\mathrm O(2)$ action and is proved without additional external assumptions. The normalized factor is $(u-(k+1)/2)/(u+(k+1)/2)$.
    The cited Knapp--Stein existence and normalization characterization remains one explicit axiom. The combined
    build and principal axiom checks passed.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourPlaneOriginalKnappStein
  - ClassicalFPP.SectionFourPlaneReflectedKnappStein
  - ClassicalFPP.SectionFourPlaneInverseTransposeEquiv
  declarations:
  - ClassicalFPP.SectionFour.RealPlane.planeKnappStein_original_transition_of_lowest_circle
  - ClassicalFPP.SectionFour.RealPlane.planeKnappStein_original_reflected_transition_of_lowest_circle
  - ClassicalFPP.SectionFour.RealPlane.exists_planeOriginalInverseTransposeEquiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exchange of a real plane and a real line

**Statement.** For a discrete series plane $D_k|\det|^t$ of lowest circle weights $\pm k$, $k\geq2$, and a real character of exponent $x$, the transition from the $\mathrm{SO}(3)$ type $V_k$ to $V_{k+1}$ has parameter $u=x\pm t$ and constant $\kappa=(k+1)/2$ in the normalization of [[node:classical_fpp.result_3_7|Lemma 3.7]].

**Proof.**

1. Evaluate the orthogonal tensor Casimir on $V_{k+1}$, obtaining $2-k$. Plane weights $\pm(k+2)$ are absent.
2. Show the multiplication coefficient at circle weight $k$ is nonzero and apply the rank-one transition formula.
3. Transport the complete plane datum and normalized operator through the proved inverse-transpose equivalence to obtain the orientation $u=x+t$. $\square$

**Scope.** Both orientations $u=x-t$ and $u=x+t$ are checked for every original irreducible plane Harish--Chandra module with least absolute circle weight $k\geq2$. The inverse-transpose equivalence respects the full $\mathrm O(2)$ action and is proved without additional external assumptions. The normalized factor is $(u-(k+1)/2)/(u+(k+1)/2)$. The cited Knapp--Stein existence and normalization characterization remains one explicit axiom. The combined build and principal axiom checks passed.

**Existing declarations.** `ClassicalFPP.SectionFour.RealPlane.tensorCasimir_activeEvaluation`, `ClassicalFPP.SectionFour.RealPlane.transition_constant_of_tensorCasimir`, `ClassicalFPP.SectionFour.RealPlane.targetHighest_lowering_evaluation`, `ClassicalFPP.SectionFour.RealPlane.generated_highest_irreducible`, `ClassicalFPP.SectionFour.RealPlane.targetSubmodule_irreducible`, `ClassicalFPP.SectionFour.RealPlane.targetSubmodule_fiber_weight_dimensions`, `ClassicalFPP.SectionFour.RealPlane.targetSubmodule_planeDerived_weights_vanish`, `ClassicalFPP.SectionFour.RealPlane.targetSubmodule_crossCasimir`, `ClassicalFPP.SectionFour.RealPlane.normalizedPlaneEvaluation_on_target`, `ClassicalFPP.SectionFour.RealPlane.normalizedPlaneInducingAction_part`, `ClassicalFPP.SectionFour.RealPlane.middle_eigenvector_in_extremal_span`, `ClassicalFPP.SectionFour.RealPlane.planeEvaluation_range_extremal`, `ClassicalFPP.SectionFour.RealPlane.derivedPlaneEvaluation_vanishes_on_target`, `ClassicalFPP.SectionFour.RealPlane.fullPlaneInducingEvaluation_on_target`, `ClassicalFPP.SectionFour.RealPlane.oppositePlaneParabolicPart_halfTrace`, `ClassicalFPP.SectionFour.RealPlane.normalizedOppositePlaneInducingAction_part`, `ClassicalFPP.SectionFour.RealPlane.realPlane_inducing_evaluations`, `ClassicalFPP.SectionFour.RealPlane.jointTargetMap_zero_of_positive_zero`, `ClassicalFPP.SectionFour.RealPlane.jointTargetMap_finrank_one`, `ClassicalFPP.SectionFour.RealPlane.plane_group_reflection_reverses_cartan`, `ClassicalFPP.SectionFour.RealPlane.plane_compactIntertwiner_finrank_one`, `ClassicalFPP.SectionFour.RealPlane.actualCompactLieSubmodule_has_smooth_subrepresentation`, `ClassicalFPP.SectionFour.RealPlane.actualCompactLieHom_intertwines`, `ClassicalFPP.SectionFour.RealPlane.plane_normalized_action_intertwines`, `ClassicalFPP.SectionFour.RealPlane.plane_compactSection_transition`.

**Direct dependencies.** [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.section_four_proofs|Signed contents, central weights and local constants in Section 4]], [[node:classical_fpp.section_four_plane|Highest-weight component, normalized action, and derived plane vanishing]].

[Paper, p. 15](../../../../paper/FPP_Classical_Revised.pdf#page=15) · [TeX source, line 813](../../../../paper/FPP_Classical_Revised.tex#L813).
