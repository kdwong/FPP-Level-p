# Reuse of algebraic results

## Scope of the remaining proofs

The revised paper specifies the work required for Theorem 1.1. For each new Lean proof, identify the numbered result and the hypothesis to be discharged. Search the local declarations, the pinned ABPTV revision and mathlib for that statement. Apply the existing result directly when its hypotheses agree. Add only the missing comparison or specialization, and keep the proof concise.

Continue the separate work on cohomological induction. Theorem 2.3 uses the lowest-type correspondence and the signature on the bottom layer. The hypothesis of Theorem 1.1 concerns an isomorphism with an actual nonzero weakly good induced module. These requirements also govern induction in stages and the descent in Lemma 10.1.

For real parabolic induction, use the selected Langlands image and the meromorphic factorization recorded in the [register of external inputs](paper/admissions.md). Lemmas 3.10–3.11 and Theorem 3.12 still require the specified tempered summand, regularity of the necessary reorderings on the two compact types, and injectivity of the complementary factors on the detecting type. In each classical family, establish these properties for the inducing data and parameters in its proof.

For each classical parabolic, specialize induction in stages, compact restriction and normalization to the datum used in the paper. For general linear flags the corresponding theorem on induction in stages is available directly.

## Results in ABPTV and in this project

The dependency is pinned at [`c3863ce916ca`](https://github.com/kdwong/ABPTV/tree/c3863ce916cae85f3bc6f228628ff3afd87627e1). The following are individual files and declarations in that revision.

| Source | Declaration | Use |
|---|---|---|
| [IsotypicEvaluation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/IsotypicEvaluation.lean) | `multiplicityEvaluation` | Evaluation on a full compact multiplicity space; take its range for $X[\tau]$. |
| [InvariantHermitianForms](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/InvariantHermitianForms.lean) | `IsInvariantHermitianForm` | Group isometries and infinitesimal skew-adjointness; specialize to $K_0$ and $\mathfrak g_0$. |
| [InfinitesimalCharacters](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/InfinitesimalCharacters.lean) | `HasInfinitesimalCharacter` | Scalar action of the center of the enveloping algebra; construct the shifted central character of $\Lambda$. |
| [HermitianPositivityConstantRank](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/HermitianPositivityConstantRank.lean) | `posSemidef_of_continuous_of_rank_eq` | Positive semidefiniteness in a constant-rank matrix family. |
| [SphericalFPP/Deformation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Deformation.lean) | `rank_mul_eq_of_isUnit`, `not_posSemidef_of_negative_limit` | Finite matrix lemmas for the deformation. For (3.4), the local [restricted rank lemma](../../lean/ClassicalFPP/RestrictedRank.lean) and [selected image multiplicity theorem](../../lean/ClassicalFPP/LanglandsImageMultiplicity.lean) apply under injectivity on the image of the first factor. |
| [SphericalFPP/Coordinates](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Coordinates.lean) | `typeB_simple_coroot_violation_iff` | Coordinate form of a type $B$ violation. |
| [SphericalFPP/Coroots](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Coroots.lean) | `one_lt_positive_coroot_pairing_outside_levi` | Levi coroot comparison under the specified pairing hypotheses. |
| [StandardRootSets](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/AlgebraicGroups/RootData/StandardRootSets.lean) | `rootSetB`, `rootSetC`, `rootSetD` | Coordinate root sets of the classical systems. |


For Definition 2.1 and equation (3.4), apply exactness of $\operatorname{Hom}_K(V_\tau,-)$ and the canonical isomorphism $\operatorname{Hom}_K(V_\tau,X)\otimes V_\tau\simeq X[\tau]$. Full isotypic spaces form an algebraic direct sum over isomorphism classes for the entire compact group. [Exact compact multiplicities](nodes/ClassicalFPP.Foundations/compact.md)

The source of [jointActionAlgebra](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/JointActionAlgebra.lean) gives the elementary two-action subalgebra. State its submodule criterion on the algebraic pair. The upstream [type A image calculation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAParabolicImageMultiplicity.lean) uses smooth compact representations. The local [algebraic image equivalence](nodes/ClassicalFPP.Foundations/image_core.md) applies to an arbitrary completely reducible source.

ABPTV's spherical FPP theorem concerns unitarizability of spherical representations. Its Section 13 intertwiner input concerns that particular family. The present proof requires an irreducible image for the selected tempered datum, possibly singular reorderings on specified compact types, and signed vectors on the actual quotient.
