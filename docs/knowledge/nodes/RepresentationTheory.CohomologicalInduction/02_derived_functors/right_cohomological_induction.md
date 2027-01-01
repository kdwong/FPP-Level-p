---
id: classical_fpp.right_cohomological_induction
title: Right derived Zuckerman functors and normalized cohomological induction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.abelian_pair_modules
- classical_fpp.algebraic_injective_resolutions
- classical_fpp.zuckerman_resolution_independence
- classical_fpp.rational_right_adjoints
- classical_fpp.parabolic_determinant_normalization
source:
  spans:
  - artifact: proof-classicalfpp-zuckermanderived
    locator: line 172, ClassicalFPP.ProperThetaStableParabolic.isCohomologicallyInduced_iff_nonempty_iso_right
lean:
  repository: fpp
  modules:
  - SharedGK.FullParabolic.FixedCompactGroup
  - ClassicalFPP.ZuckermanDerived
  - SharedGK.Normalization.Normalization
  - ClassicalFPP.RightCohomologicalFunctor
  - SharedGK.DerivedFunctors.RightDerived
  - SharedGK.Comparison.CanonicalRight
  - SharedGK.FullParabolic.FullParabolic
  declarations:
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.rightInduction_succ
  - ClassicalFPP.Representations.enoughInjectives
  - ClassicalFPP.Representations.zuckermanDerived
  - ClassicalFPP.Representations.isDerivedZuckerman_nonempty_iso
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInduction
  - ClassicalFPP.ProperThetaStableParabolic.normalizedParabolicMap
  - ClassicalFPP.ProperThetaStableParabolic.normalizedCoinductionFunctor_additive
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInductionFunctor
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInductionFunctor_obj
  - ClassicalFPP.ProperThetaStableParabolic.isCohomologicallyInduced_iff_nonempty_iso_right
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.rightCohomologicalInduction
  - ClassicalFPP.ABPTV.rightInductionIdentity
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.inductionIso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Right derived Zuckerman functors and normalized cohomological induction

**Normalization.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a parabolic subalgebra with nilradical $\mathfrak u$, and let $L$ be the compact Levi subgroup. Tensor the Levi module with $\bigwedge^{\dim\mathfrak u}\mathfrak u$, inflate along $\mathfrak q\to\mathfrak l$, apply rational Lie coinduction and take the right derived Zuckerman functor in `Langlands.HarishChandra.GK`. The natural isomorphism `rightInductionIdentity` identifies its value in each degree with the coordinate construction. For the full parabolic, the determinant line is trivial and the degree-zero functor is naturally isomorphic to the identity.

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs satisfying the hypotheses for rational algebraic Zuckerman induction. Denote the Zuckerman functor by $\Gamma$ and its $j$th right derived functor by $\mathsf R^j\Gamma$. Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic with $H=L\cap K$. For an algebraic $(\mathfrak l,H)$-module $Z$, write $C_{\mathfrak q}(Z)$ for the rational coinduction of $Z\otimes\det\mathfrak u$ from $\mathfrak q$, with $\mathfrak u$ acting trivially before coinduction. For every integer $j\ge0$ and algebraic $(\mathfrak g,K)$-module $X$, the relation that $X$ is cohomologically induced from $Z$ in degree $j$ holds if and only if
```math
X\simeq \mathsf R^j\Gamma(C_{\mathfrak q}(Z)).
```

The object $C_{\mathfrak q}(Z)$ is the value of an additive functor in $Z$. Composition with $\mathsf R^j\Gamma$ defines the normalized cohomological induction on maps as well as on objects.

**Proof plan.**

1. Every algebraic pair module embeds into an injective algebraic pair module. Thus the right derived functor exists, and its value on a module is computed by applying $\Gamma$ to an injective resolution and taking cohomology.
2. The adjunction for rational parabolic coinduction identifies every choice of the normalized coinduced module with $C_{\mathfrak q}(Z)$. Functoriality gives the forward implication. For the converse, choose an injective resolution of $C_{\mathfrak q}(Z)$ and transport the cohomology along the given isomorphism.
3. Determinant twisting and inflation preserve an equivariant homomorphism of the inducing modules. The normalized coinduced map is its unique lift along evaluation at the enveloping unit. The uniqueness proves the identity, composition, and additivity laws. Composing with the derived Zuckerman functor gives the stated functor. $\square$

**Scope.** The equivalence applies in every degree. The comparison with the left derived Bernstein construction and positivity of the induced form in the weakly good range remain open in Lean. [Knapp–Vogan, Introduction, §5](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Corollary.** If the compact homomorphism is the identity, the normalized functor vanishes in every positive degree. This also applies to a proper Lie subalgebra.

**Proof.** The corresponding ordinary compact functor is naturally isomorphic to the identity. Consequently the ordinary compact functor preserves exactness in positive degrees of the chosen resolution. Its homology in those degrees vanishes. $\square$
