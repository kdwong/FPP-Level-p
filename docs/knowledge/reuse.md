# Algebraic results in ABPTV

The dependency is pinned at [`c3863ce916ca`](https://github.com/kdwong/ABPTV/tree/c3863ce916cae85f3bc6f228628ff3afd87627e1). The following are individual files and declarations in that revision.

| Source | Declaration | Use |
|---|---|---|
| [IsotypicEvaluation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/IsotypicEvaluation.lean) | `multiplicityEvaluation` | Evaluation on a full compact multiplicity space; take its range for $X[\tau]$. |
| [InvariantHermitianForms](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/InvariantHermitianForms.lean) | `IsInvariantHermitianForm` | Group isometries and infinitesimal skew-adjointness; specialize to $K_0$ and $\mathfrak g_0$. |
| [InfinitesimalCharacters](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/InfinitesimalCharacters.lean) | `HasInfinitesimalCharacter` | Scalar action of the center of the enveloping algebra; construct the shifted central character of $\Lambda$. |
| [HermitianPositivityConstantRank](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/HermitianPositivityConstantRank.lean) | `posSemidef_of_continuous_of_rank_eq` | Positive semidefiniteness in a constant-rank matrix family. |
| [SphericalFPP/Deformation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Deformation.lean) | `rank_mul_eq_of_isUnit`, `not_posSemidef_of_negative_limit` | Finite matrix lemmas for the deformation; supply the restricted-injectivity version used in (2.3). |
| [SphericalFPP/Coordinates](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Coordinates.lean) | `typeB_simple_coroot_violation_iff` | Coordinate form of a type $B$ violation. |
| [SphericalFPP/Coroots](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Coroots.lean) | `one_lt_positive_coroot_pairing_outside_levi` | Levi coroot comparison under the specified pairing hypotheses. |
| [StandardRootSets](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/AlgebraicGroups/RootData/StandardRootSets.lean) | `rootSetB`, `rootSetC`, `rootSetD` | Coordinate root sets of the classical systems. |


The Lean sources in this repository import the compact evaluation map and the mathlib theory of intertwiners and completely reducible representations. Further files in the table are proposed for use at the stated steps.

The source of [jointActionAlgebra](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/JointActionAlgebra.lean) gives the elementary two-action subalgebra. State its submodule criterion on the algebraic pair. The upstream [type A image calculation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAParabolicImageMultiplicity.lean) uses smooth compact representations. The local [algebraic image equivalence](nodes/ClassicalFPP.Foundations/image_core.md) applies to an arbitrary completely reducible source.

ABPTV's spherical FPP theorem concerns unitarizability of spherical representations. Its Section 13 intertwiner input concerns that particular family. The present proof requires an irreducible image for the selected tempered datum, possibly singular reorderings on specified compact types, and signed vectors on the actual quotient.
