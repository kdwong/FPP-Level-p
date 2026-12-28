---
id: classical_fpp.spin_cover_smooth
title: The actual compact spin cover and smooth Clifford representations
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_representations
source:
  spans:
  - artifact: proof-langlandslean-representationtheory-realcoveringgroups-spincliffordcompactrepresentation
    locator: line 64, Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_evenCliffordCompact
lean:
  repository: abptv
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinActualCover
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordCompactRepresentation
  declarations:
  - Langlands.RealCoveringGroups.exists_definiteSpin_actualCover
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_evenCliffordCompact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The actual compact spin cover and smooth Clifford representations

**Statement.** In definite real dimension at least two, the actual Clifford spin group is a compact double cover of the special orthogonal group, with central kernel $\{1,-1\}$ and the prescribed defining action. Every finite-dimensional even Clifford representation induces a smooth representation in the covered compact Lie-group structure.

**Proof plan.**

1. Reuse the existing actual-cover theorem and the existing smoothness theorem for even Clifford representations from the pinned ABPTV dependency. Both declarations have been checked to use only the standard logical axioms. $\square$

**Scope.** These are the original ABPTV declarations. Their covered compact atlas and real even Clifford action are part of the smoothness statement. Identifying that action with the present half-spin action supplies the smoothness needed for its compact sections.
