---
id: classical_fpp.real_parameter_def
title: Dominance, central characters and the FPP inequalities
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
lean:
  repository: fpp
  modules:
  - ClassicalFPP.InfinitesimalCharacter
  - ClassicalFPP.RationalFirstLevel
  declarations:
  - ClassicalFPP.PositiveCartan.DominantRealParameter
  - ClassicalFPP.PositiveCartan.DominantRealParameter.centralCharacter
  - ClassicalFPP.PositiveCartan.centralCharacter_eq_iff
  - ClassicalFPP.PositiveCartan.DominantRealParameter.OutsideFPP
  - ClassicalFPP.PositiveCartan.DominantRealParameter.outsideFPP_iff
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Dominance, central characters and the FPP inequalities

**Statement.** Choose a positive system for the full complex root system. A dominant real parameter $\Lambda$ defines $\chi_\Lambda=\operatorname{ev}_{\Lambda+\rho}\circ p_{\mathrm{opp}}$ using the opposite Harish–Chandra projection. Equality of two such central characters is equivalent to Weyl conjugacy. The parameter lies outside the fundamental parallelepiped exactly when a simple-coroot pairing exceeds $1$.

**Proof plan.**

1. Use the positive system for both the dominance inequalities and the Harish–Chandra shift. Apply the existing Weyl-orbit comparison and negate the upper bounds on the simple coroots.

**Scope.** Lean checks the definitions and proves the Weyl-orbit and outside-FPP equivalences. Coordinate descriptions in the separate classical families remain a separate step.
