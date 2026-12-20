---
id: classical_fpp.character
title: Real infinitesimal character
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.real_parameter_def
- classical_fpp.dominant_character_uniqueness
- classical_fpp.algebraic_induction_central_character
- classical_fpp.pair
- classical_fpp.roots
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
lean:
  repository: fpp
  modules:
  - ClassicalFPP.InfinitesimalCharacter
  - ClassicalFPP.DominantCharacter
  - ClassicalFPP.RealInfinitesimalCharacter
  declarations:
  - ClassicalFPP.dominantRealCharacter_unique
  - ClassicalFPP.PositiveCartan.hasRealInfinitesimalCharacter_iff_existsUnique
  - ClassicalFPP.PositiveCartan.HasRealInfinitesimalCharacter
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Real infinitesimal character

**Statement.** Let $X$ be a complex $\mathfrak g$-module. It has real infinitesimal character relative to a positive Cartan if there is a parameter $\Lambda$ in the closed dominant chamber in the real span of the full complex roots for which each $z\in Z(U(\mathfrak g))$ acts by the scalar $\chi_\Lambda(z)$. The character $\chi_\Lambda$ is evaluation of the opposite Harish–Chandra projection at $\Lambda+\rho$. If $X\ne0$, such a dominant parameter is unique.

**Proof plan.**

1. Equality of scalar actions on a nonzero vector gives equality of the characters. Apply the Weyl-orbit comparison and uniqueness in the closed dominant chamber. For algebraic Borel coinduction apply the one-sided Cartan congruence and use evaluation of the enveloping-linear functions.

**Scope.** The real-character predicate and uniqueness apply to the full complex Lie algebra, without a simplicity restriction. The one-sided Borel central-action formula and the identity $\rho_{\mathfrak g}=\rho_{\mathfrak l}+\rho_{\mathfrak u}$ are checked separately. A relative projection to the center of an arbitrary Levi and the parameter comparison for full normalized induction remain to be verified.
