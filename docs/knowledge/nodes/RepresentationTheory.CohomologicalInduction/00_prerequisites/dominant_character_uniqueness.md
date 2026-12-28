---
id: classical_fpp.dominant_character_uniqueness
title: Uniqueness of the dominant real infinitesimal character parameter
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.real_parameter_def
source:
  spans:
  - artifact: proof-classicalfpp-dominantcharacter
    locator: line 87, ClassicalFPP.dominantRealCharacter_unique
lean:
  repository: fpp
  modules:
  - ClassicalFPP.DominantCharacter
  declarations:
  - ClassicalFPP.eq_of_weyl_of_dominant
  - ClassicalFPP.dominantRealCharacter_unique
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniqueness of the dominant real infinitesimal character parameter

**Statement.** Fix a positive Cartan for the full complex Lie algebra. If two dominant real parameters give the same shifted Harish–Chandra central character, then the parameters are equal.

**Proof plan.**

1. Apply the Weyl-orbit comparison for central characters. In a nonidentity Weyl element choose a simple inversion. The simple-coroot pairing of the original weight is nonnegative, and the corresponding negative-coroot pairing of its dominant translate is nonpositive. Hence the pairing vanishes and the corresponding reflection fixes the original weight. Induct on the number of inversions.

**Scope.** The proof allows weights on chamber walls. The induction character formula for a Levi remains a separate assertion.
