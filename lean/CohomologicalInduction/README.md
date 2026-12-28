# Formalized properties of cohomological induction

[Subject index](../SharedGK/README.md) · [Definitions and use in another project](../CohomologicalInduction.md) · [Mathematical proofs](Proofs.md)

The [separate library](lakefile.toml) and the formalization of the paper share their Lean sources. The first five entries concern general algebraic pairs. The last three record the compact comparison and its use with the extra Cartan and Hermitian data. The references distinguish the definition of a functor from the proof of a property of that functor.

## Algebraic modules and functors

### 1. The common category of a pair

Let $`H=(\mathfrak g,K)`$ be an algebraic Harish–Chandra pair. A module has a rational action of the whole group $`K`$ compatible with the Lie action and its differential. Morphisms intertwine both actions. The Harish–Chandra objects are the admissible modules finitely generated over the enveloping algebra. The two finiteness conditions are imposed on the objects of the Serre subcategory. The resolutions are taken in the ambient abelian category.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/00_prerequisites/kv_pair.md) · [`isHC_iff`](../SharedGK/Representations.lean#L34)

### 2. The four adjunctions

For a stable Lie subalgebra the left adjoint to restriction is induction by the enveloping algebra. The right adjoint is rational coinduction. For compatible compact groups the right adjoint to ordinary restriction is Zuckerman’s functor. Bernstein’s functor is left adjoint to completed restriction.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/01_adjunctions/kv_adjoints.md) · [`inductionAdjunction`](../SharedGK/Lie.lean#L205) · [`coinductionAdjunction`](../SharedGK/Stable.lean#L90) · [`zuckermanAdjunction`](../SharedGK/CompactRestriction.lean#L73) · [`bernsteinAdjunction`](../SharedGK/BernsteinAdjunction.lean#L102)

### 3. Injective and projective resolutions

The ambient category admits both injective and projective resolutions.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/01_adjunctions/kv_resolutions.md) · [`cofree_injective`](../SharedGK/Injectives.lean#L33) · [`instEnoughInjectives`](../SharedGK/Injectives.lean#L67) · [`instEnoughProjectives`](../SharedGK/Projectives.lean#L82) · [`injectiveResolution`](../SharedGK/Injectives.lean#L71) · [`projectiveResolution`](../SharedGK/Projectives.lean#L87)

### 4. Normalization and the derived functors

Fix a compatible compact homomorphism and a stable Levi projection. Twist the inducing object by the determinant of the nilradical and inflate it. For the left functor use the opposed projection, Lie induction and the left derived Bernstein functor. For the right functor use Lie coinduction and the right derived Zuckerman functor. The degree is any nonnegative integer. The left construction includes the opposed-subalgebra data.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/02_derived_functors/kv_normalized.md) · [`normalizedInduction`](../SharedGK/Opposed.lean#L69) · [`normalizedCoinduction`](../SharedGK/Opposed.lean#L48) · [`leftBernstein`](../SharedGK/Compact.lean#L107) · [`rightZuckerman`](../SharedGK/CompactRestriction.lean#L79) · [`leftCohomologicalInduction`](../SharedGK/Derived.lean#L24) · [`rightCohomologicalInduction`](../SharedGK/RightDerived.lean#L23)

### 5. An unchanged compact group and the full parabolic

For the identity compact map the positive degrees of both normalized functors vanish. For the full parabolic the degree-zero functors identify with the identity.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/02_derived_functors/kv_identity.md) · [`rightInduction_succ`](../SharedGK/FixedCompactGroup.lean#L59) · [`leftInduction_succ`](../SharedGK/FixedCompactGroup.lean#L63) · [`inductionIso`](../SharedGK/FullParabolic.lean#L105) · [`leftInductionIso`](../SharedGK/FullLeft.lean#L36)

## Compact comparison and forms

### 6. Compact change of groups and the middle degree

The change of groups induces a natural comparison on the right derived functors. For a Cartan pair and the compatible data of the bottom-layer construction, the middle comparison identifies the two ambient compact realizations. Compact evaluation commutes with the comparison. The latter identity is required to identify the images of the compact maps.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/02_derived_functors/kv_comparison.md) · [`changeInduction`](../SharedGK/CompactBaseChange.lean#L66) · [`changeZuckerman`](../SharedGK/CompactBaseChange.lean#L74) · [`changeRightZuckerman`](../SharedGK/CompactBaseChange.lean#L80) · [`hasAmbientComparison`](../SharedGK/AmbientMiddle.lean#L33)

### 7. The image of the left bottom layer

Write $`b`$ for the compact map and $`i:W\hookrightarrow \mathcal L_{\mathfrak q,S}(Z)`$, $`p:W\twoheadrightarrow X`$ for the selected subquotient. Its bottom layer is $`p(i^{-1}(\operatorname{im} b))`$.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/03_bottom_layer/kv_selection.md) · [`leftBottomLayerMap`](../SharedGK/LeftBottomLayer.lean#L85) · [`leftImageInQuotient_eq`](../SharedGK/LeftBottomLayer.lean#L133) · [`prescribed_pullback`](../SharedGK/PrescribedPullback.lean#L30) · [`comparesBottomLayers`](../SharedGK/LeftCorrespondence.lean#L36) · [`exists_left_image`](../SharedGK/LeftCorrespondence.lean#L45)

### 8. The Hermitian form on compact multiplicities

For a finite-dimensional irreducible compact type $`U`$, a positive invariant form on $`U`$ gives the factor on $`\operatorname{Hom}_K(U,X)`$ by evaluation. For a nondegenerate invariant form on an admissible module the sum of the two indices is the dimension of this Hom space. The comparisons for a selected layer are made on the compact copies lying in that layer.

[Proof and hypotheses](../../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/04_hermitian_forms/kv_multiplicity.md) · [`exists_multiplicityForm`](../SharedGK/HomMultiplicity.lean#L31) · [`compact_signature_dimension`](../SharedGK/MultiplicityDimension.lean#L24) · [`exists_copy_equiv`](../SharedGK/MultiplicitySpaces.lean#L51) · [`compactCopiesIso_inertia`](../SharedGK/MultiplicitySpaces.lean#L108) · [`selectedLeftWithMultiplicities`](../SharedGK/LeftMultiplicitySignatures.lean#L156)

## Application to the paper

For [Theorem 2.3](../verification/README.md) the lowest weight fixes the compatible Cartan data and the parabolic lies above its lowest-type parabolic. The proof treats arbitrary compact multiplicity spaces. It gives equality for the full parabolic. The [eleven formulations](../verification/Theorem23.json) are recorded separately from the range applications.
