# Cohomological induction

[Results and proofs](../CohomologicalInduction.md#results-and-proofs) · [Catalogue of formalized properties](../CohomologicalInduction/README.md) · [Theorem 2.3](../verification/README.md)

The 17 folders contain 145 Lean files. Each folder gives the main results,
their proofs and an index of its files. The middle column links to all
355 public lemmas and theorems, grouped by file. The counts exclude
definitions, instances and private auxiliary results.
The [general entry point](../SharedGK.lean) is `import SharedGK`.
For a particular proof, the folder and the file give the rest of the import.
For example, the Lie adjunctions are in `SharedGK.LieInduction.Lie` and
`SharedGK.LieInduction.Stable`. The names of the declarations are unchanged.

## Pairs, representations and adjunctions

| Proof folder | Public lemmas and theorems | Where to begin |
| --- | ---: | --- |
| [Algebraic modules](Modules/) | [51](Modules/README.md#lemmas-and-theorems) | [Harish–Chandra condition](Modules/Representations.lean#L34), [presentations](Modules/Coordinates.lean#L39), [restriction](Modules/Restriction.lean#L17), [Lie automorphisms](Modules/LiePullback.lean#L92) |
| [Rational representations](RationalRepresentations/) | [24](RationalRepresentations/README.md#lemmas-and-theorems) | [Coactions](RationalRepresentations/ComplexPoints.lean#L88), [complete reducibility](RationalRepresentations/Reductivity.lean#L38), [compact real forms](RationalRepresentations/RealPoints.lean#L65) |
| [Admissibility and subquotients](Subquotients/) | [26](Subquotients/README.md#lemmas-and-theorems) | [Finite sources](Subquotients/FiniteSources.lean#L106), [subquotients](Subquotients/SubquotientCriterion.lean#L27), [simple constituents](Subquotients/Subquotients.lean#L44) |
| [Lie induction and coinduction](LieInduction/) | [28](LieInduction/README.md#lemmas-and-theorems) | [Reciprocity](LieInduction/Lie.lean#L187), [the right adjoint](LieInduction/RightAdjoint.lean#L86), [exactness](LieInduction/LieExact.lean#L58), [intersections](LieInduction/Intersection.lean#L46) |
| [Hecke algebras](HeckeAlgebras/) | [21](HeckeAlgebras/README.md#lemmas-and-theorems) | [Local identities](HeckeAlgebras/Hecke.lean#L44), [recovery](HeckeAlgebras/HeckeRecovery.lean#L137), [intertwiners](HeckeAlgebras/Hecke.lean#L62) |
| [Bernstein and Zuckerman functors](CompactFunctors/) | [12](CompactFunctors/README.md#lemmas-and-theorems) | [Balanced tensor product](CompactFunctors/Compact.lean#L89), [completed restriction](CompactFunctors/BernsteinAdjunction.lean#L102), [ordinary restriction](CompactFunctors/CompactRestriction.lean#L73) |
| [Resolutions](Resolutions/) | [8](Resolutions/README.md#lemmas-and-theorems) | [Injective resolutions](Resolutions/Injectives.lean#L71), [projective resolutions](Resolutions/Projectives.lean#L87) |

## Normalization and derived induction

| Proof folder | Public lemmas and theorems | Where to begin |
| --- | ---: | --- |
| [Character twists](CharacterTwists/) | [27](CharacterTwists/README.md#lemmas-and-theorems) | [Inversion](CharacterTwists/DirectTwist.lean#L40), [derived twists](CharacterTwists/DirectTwist.lean#L106), [determinant characters](CharacterTwists/Determinant.lean#L32) |
| [Normalization](Normalization/) | [22](Normalization/README.md#lemmas-and-theorems) | [Inflation](Normalization/Opposed.lean#L27), [opposed projections](Normalization/Opposed.lean#L18), [ordinary comparison](Normalization/OppositeComparison.lean#L62), [infinitesimal characters](../ClassicalFPP/RightCohomologicalSubquotientCharacter.lean#L110) |
| [Derived functors](DerivedFunctors/) | [4](DerivedFunctors/README.md#lemmas-and-theorems) | [Left induction](DerivedFunctors/Derived.lean#L24), [right induction](DerivedFunctors/RightDerived.lean#L23), [change of groups](DerivedFunctors/CompactBaseChange.lean#L80), [relative complexes](DerivedFunctors/README.md#compact-multiplicities), [vanishing](DerivedFunctors/README.md#vanishing-above-the-middle-degree) |
| [Full parabolic](FullParabolic/) | [14](FullParabolic/README.md#lemmas-and-theorems) | [Positive degrees](FullParabolic/FixedCompactGroup.lean#L45), [left identity](FullParabolic/FullLeft.lean#L36), [right identity](FullParabolic/FullParabolic.lean#L105) |
| [Parabolic pairs](ParabolicPairs/) | [10](ParabolicPairs/README.md#lemmas-and-theorems) | [Levi factor](ParabolicPairs/InductionPairs.lean#L161), [Levi projections](ParabolicPairs/LeviProjections.lean#L49), [induction in stages](ParabolicPairs/README.md#induction-in-stages) |
| [Comparison](Comparison/) | [9](Comparison/README.md#lemmas-and-theorems) | [Left](Comparison/CanonicalLeft.lean#L67) and [right](Comparison/CanonicalRight.lean#L25) coefficient formulas, [middle degree](Comparison/AmbientMiddle.lean#L33), [weakly good range](Comparison/README.md#the-weakly-good-range) |

## Bottom layers and signatures

| Proof folder | Public lemmas and theorems | Where to begin |
| --- | ---: | --- |
| [Bottom-layer maps](BottomLayer/) | [20](BottomLayer/README.md#lemmas-and-theorems) | [Left](BottomLayer/LeftBottomLayer.lean#L85) and [right](BottomLayer/DirectBottomLayer.lean#L61) maps, [pullback](BottomLayer/PrescribedPullback.lean#L30), [equality of images](BottomLayer/LeftCorrespondence.lean#L45) |
| [Lowest types](LowestTypes/) | [21](LowestTypes/README.md#lemmas-and-theorems) | [Parameter identities](LowestTypes/LeviWeights.lean#L50), [lowest types](LowestTypes/LeviWeights.lean#L59), [uniqueness](../AlgebraicFPP.lean#L107) |
| [Hermitian forms](HermitianForms/) | [24](HermitianForms/README.md#lemmas-and-theorems) | [Duality and restriction](HermitianForms/README.md#hermitian-duality), [normalization](HermitianForms/NormalizedForms.lean#L76), [inertia](HermitianForms/Inertia.lean#L36) |
| [Multiplicity spaces](MultiplicitySpaces/) | [34](MultiplicitySpaces/README.md#lemmas-and-theorems) | [Existence](MultiplicitySpaces/HomMultiplicity.lean#L31), [independence of normalization](MultiplicitySpaces/MultiplicityNormalization.lean#L44), [dimension](MultiplicitySpaces/MultiplicityDimension.lean#L24), [isotypic signatures](MultiplicitySpaces/MultiplicityIsotypic.lean#L51), [transfer of both signs](MultiplicitySpaces/MultiplicitySignatures.lean#L151) |

The [proof of the signature inequalities](../CohomologicalInduction/Proofs.md)
applies the last four subjects to the selected simple constituent.
The [eleven formulations of Theorem 2.3](../AlgebraicFPP.lean) include the
left and right assertions and the separate case of the full parabolic.
