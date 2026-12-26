---
id: classical_fpp.hc_module_def
title: Rational Harish–Chandra modules and invariant forms
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.classical_pair_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HarishChandra
  - SharedGK.Basic
  - SharedGK.Evaluation
  - SharedGK.Representations
  declarations:
  - ClassicalFPP.HarishChandraAction
  - ClassicalFPP.HarishChandraAction.IsIrreducible
  - ClassicalFPP.HarishChandraAction.locallyFinite
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm.Nondegenerate
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm.PositiveDefinite
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm.nondegenerate_of_positiveDefinite
  - ClassicalFPP.HarishChandraAction.IsUnitarizable
  - ClassicalFPP.HarishChandraAction.HasInfinitesimalCharacter
  - ClassicalFPP.PairCoordinates.harishChandra_iff_isHarishChandraModule
  - ClassicalFPP.GKModule.realize_hc
  - Langlands.HarishChandra.GK.isHC_iff
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Rational Harish–Chandra modules and invariant forms

**Definition.** Let $H=(\mathfrak g,K)$ be a complex algebraic Harish–Chandra pair. In the category `Langlands.HarishChandra.GK` of ABPTV, an object has a rational $K$-action and a Lie algebra action compatible with conjugation and with the differential of the $K$-action. The full subcategory `Langlands.HarishChandra.HC` consists of the objects finitely generated over $U(\mathfrak g)$ with finite multiplicities for the entire group $K$. A rational action corresponds to a unique $\mathbb C[K]$-coaction by `Langlands.HarishChandra.comoduleEquivalence`. Under this correspondence the condition on the two actions is precisely `IsHarishChandraModule`.

**Statement.** Define an algebraic Harish–Chandra module by a rational compact coaction, a Lie algebra action, their compatibility, finite generation, and admissibility. Define irreducibility, Hermitian invariance, nondegeneracy, unitarizability, and the action of the enveloping-algebra center by a specified character.

**Proof plan.**

1. Use coordinate-algebra comodules for the compact action and identity derivations for its differential. Local finiteness follows from the finite-subcomodule theorem. Evaluate at real points for Hermitian invariance and use the sesquilinear radical for nondegeneracy. A form is positive definite if its real diagonal value is positive at each nonzero vector. This forces both radicals to vanish. Unitarizability is existence of a positive definite invariant Hermitian form.

**Scope.** Lean checks these definitions and proves local finiteness. Isotypic orthogonality, nondegeneracy of the restrictions, and uniqueness of the invariant form have separate entries.
