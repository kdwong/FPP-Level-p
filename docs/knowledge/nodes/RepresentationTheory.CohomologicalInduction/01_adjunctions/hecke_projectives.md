---
id: classical_fpp.hecke_projectives
title: Projective presentations from local Hecke idempotents
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.balanced_tensor_adjunction
- classical_fpp.pair_hecke_reconstruction
- classical_fpp.pair_hecke_local_units
- classical_fpp.abelian_pair_modules
source:
  spans:
  - artifact: proof-classicalfpp-pairheckeprojectives
    locator: line 75, ClassicalFPP.PairHecke.enoughProjectives
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HeckeProjectives
  - ClassicalFPP.PairHeckeProjectives
  declarations:
  - ClassicalFPP.HeckeProjectives.principalHomEquiv
  - ClassicalFPP.HeckeProjectives.principal_lift
  - ClassicalFPP.HeckeProjectives.sum_lift
  - ClassicalFPP.HeckeProjectives.sum_localUnit
  - ClassicalFPP.HeckeProjectives.exists_principal_cover
  - ClassicalFPP.PairHecke.enoughProjectives
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projective presentations from local Hecke idempotents

**Statement.** Let $A$ be a complex algebra, possibly without a unit. For each idempotent $e\in A$ and each left $A$-module $V$, evaluation at $e$ gives an isomorphism $\operatorname{Hom}_A(Ae,V)\simeq eV$. Each direct sum of such left ideals has the lifting property for surjective equivariant maps. If each vector of $V$ is fixed by some idempotent of $A$, there is a surjective equivariant map from a direct sum of these ideals onto $V$. If $A$ has a directed family of left local identities, the direct sum of ideals is locally unital. Consequently the category of algebraic pair modules has enough projectives under the coalgebra decomposition hypotheses for the pair Hecke construction.

**Proof plan.**

1. Since $e^2=e$, an equivariant map from $Ae$ has $e$-fixed value at $e$. Conversely, an $e$-fixed vector $v$ defines the map $z\mapsto zv$ on $Ae$. The two constructions are inverse because $ze=z$ for $z\in Ae$.
2. An $e$-fixed vector in the target of a surjection has an $e$-fixed lift, obtained by applying $e$ to an arbitrary lift. Evaluation therefore gives the lifting property for $Ae$. The universal property of the direct sum gives the lifting property for a sum of such ideals.
3. For each vector $v$ choose an idempotent $e_v$ fixing $v$ and use the map $Ae_v\to V$ sending $e_v$ to $v$. The sum of these maps is surjective. A sufficiently large left local identity fixes the finitely many nonzero coordinates of each vector of the direct sum.
4. Apply the construction to the Hecke action of an algebraic pair module, choosing compact local idempotents. The recovered pair module is projective because Hecke intertwiners are exactly pair intertwiners and epimorphisms of pair modules are surjective. $\square$

**Scope.** The projective presentations supply the projective resolutions used to form the left derived Bernstein functors.
