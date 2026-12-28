---
id: classical_fpp.relative_pair_resolution
title: The standard relative projective resolution of the trivial pair module
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_enveloping_exactness
- classical_fpp.relative_exterior_pair
- classical_fpp.rational_induced_projectivity
- classical_fpp.compact_rational_splitting
- classical_fpp.compact_relative_chain_complex
source:
  spans:
  - artifact: proof-classicalfpp-relativepairresolution
    locator: line 30, ClassicalFPP.LieCochain.relativePairProjectiveResolution
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativePairComplex
  - ClassicalFPP.RelativePairResolution
  declarations:
  - ClassicalFPP.LieCochain.relativeEnvelopingChainCoaction
  - ClassicalFPP.LieCochain.relativeEnvelopingChainAction_atPoint
  - ClassicalFPP.LieCochain.relativeEnvelopingChainBracket_atPoint
  - ClassicalFPP.LieCochain.relativeEnvelopingInducedEquiv_colinear
  - ClassicalFPP.LieCochain.relativePairBoundary
  - ClassicalFPP.LieCochain.relativePairComplex_exactAt_succ
  - ClassicalFPP.LieCochain.relativePairAugmentation
  - ClassicalFPP.LieCochain.relativePairAugmentation_epi
  - ClassicalFPP.LieCochain.relativePairAugmentation_exact
  - ClassicalFPP.LieCochain.relativePairProjectiveResolution
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The standard relative projective resolution of the trivial pair module

**Statement.** Let $(\mathfrak a,H)$ be an algebraic pair with finite-dimensional complex Lie algebra $\mathfrak a$. Let $\mathfrak h$ be the image of the inclusion of $\operatorname{Lie}(H)$, with the compatible restricted adjoint action. Suppose $H$ is linearly reductive and its complex points separate its coordinate algebra. With the relative Chevalley–Eilenberg differential and the trivial augmentation, the terms
$$
U(\mathfrak a)\otimes_{U(\mathfrak h)}\bigwedge^n(\mathfrak a/\mathfrak h)
$$
form a projective resolution of the trivial $(\mathfrak a,H)$-module.

**Proof plan.**

1. Interchange the enveloping and exterior factors in the balanced presentation. The quotient projection and the exterior power map are rational intertwiners, so this identification commutes with the rational compact actions. The relative differential is colinear and is linear over $U(\mathfrak a)$.
2. The enveloping augmentation is invariant under the adjoint compact action and annihilates every Lie generator. It is therefore a morphism to the trivial pair module. Exactness of the underlying augmented complex gives exactness in the category of algebraic pair modules.
3. Each exterior inducing module is finite-dimensional. Linear reductivity and induction from the full compact Lie algebra give projectivity of the induced terms. The exact augmentation is a quasi-isomorphism to the trivial module placed in degree zero. $\square$

**Scope.** The construction gives the standard projective resolution under the indicated pair hypotheses. A normalized Hopf integral supplies linear reductivity when complex points separate the coordinate algebra. Further comparison with the complexes that compute the derived Bernstein and Zuckerman functors is required. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)


**Definition.** The rational coaction on relative enveloping chains, before compact coinvariants, is retained as `relativeEnvelopingChainCoaction`. It is the same coaction used in the established standard relative pair complex.

**Lemma.** The evaluated adjoint coaction preserves the Lie bracket, and the evaluated enveloping coaction preserves the negative right regular coefficient action. These are the existing equivariance identities underlying the standard relative complex, now retained as public lemmas for the canonical comparison of algebraic pairs.

**Proof.** Apply the previously proved bracket and enveloping-action equivariance statements. The named relative coaction is the existing relative quotient coaction, with no change of normalization. $\square$

The complete principal source and the three additional declarations were verified. The three additional declarations and the existing induced-equivalence, boundary and augmentation declarations passed examination after import, with only the standard axioms. The preceding source is preserved; the only source changes are these additional public statements and the name for the existing coaction.
