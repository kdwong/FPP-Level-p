---
id: classical_fpp.zuckerman_relative_tensor_projection
title: Compatibility of the Zuckerman tensor projection with relative cohomology
kind: proposition
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.zuckerman_tensor_projection
- classical_fpp.relative_pair_coefficients
source:
  spans:
  - artifact: zuckerman-relative-tensor
    locator: Lines 57 and 114, the Ext comparison and its relative cohomology specialization
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairTensorExtCoherence
  - ClassicalFPP.ZuckermanRelativeTensorProjection
  declarations:
  - ClassicalFPP.Representations.tensorHomInjectiveExt_comparison
  - ClassicalFPP.Representations.zuckermanRestrictedTensorExtIso_canonical
  - ClassicalFPP.LieCochain.zuckermanRelativeTensorExt_comparison
  - ClassicalFPP.LieCochain.zuckermanCompactHomIsoRelativeCohomology_projection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compatibility of the Zuckerman tensor projection with relative cohomology

**Proposition.** Assume the hypotheses of the [[node:classical_fpp.zuckerman_tensor_projection|derived Zuckerman tensor projection]] and of the [[node:classical_fpp.relative_pair_coefficients|relative cohomology formula for compact multiplicities]]. Let $W,T$ be finite-dimensional modules for the larger compact pair, let $Y$ be a module for the smaller pair, and let $n\geq 0$. Under the relative cohomology formula, tensor transposition on morphisms from $W\otimes T$ into $R^n\Gamma(Y)$, followed by the derived tensor projection, agrees with tensor transposition in the relative cochain computation.

**Proof.** The injective and projective transpositions both induce the map on Ext defined by applying the exact right adjoint and precomposing with the adjunction unit. The inverse of the tensor comparison for restriction identifies the two source modules. Under the relative cohomology identification, precomposition with this comparison induces the contragredient morphism on coefficients. The projective comparison for the standard relative resolution then gives the required equality. $\square$
