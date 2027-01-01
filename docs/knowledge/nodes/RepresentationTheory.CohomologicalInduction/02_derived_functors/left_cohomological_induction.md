---
id: classical_fpp.left_cohomological_induction
title: Left derived Bernstein functors and normalized cohomological induction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.bernstein_tensor
- classical_fpp.hecke_projectives
- classical_fpp.rational_determinant_twist
- classical_fpp.rational_induction_comparison
source:
  spans:
  - artifact: proof-classicalfpp-bernsteinderived
    locator: line 78, ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction
lean:
  repository: fpp
  modules:
  - SharedGK.FullParabolic.FixedCompactGroup
  - ClassicalFPP.BernsteinDerived
  - SharedGK.DerivedFunctors.Derived
  - SharedGK.Comparison.CanonicalLeft
  - SharedGK.FullParabolic.FullLeft
  declarations:
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.leftInduction_succ
  - ClassicalFPP.PairHecke.bernsteinDerived
  - ClassicalFPP.PairHecke.bernsteinDerived_isoResolution
  - ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.leftCohomologicalInduction
  - ClassicalFPP.ABPTV.leftInductionIdentity
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.leftInductionIso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Left derived Bernstein functors and normalized cohomological induction

**Normalization.** For $\mathfrak q=\mathfrak l\oplus\mathfrak u$ with opposed parabolic $\overline{\mathfrak q}$, tensor the Levi module with $\bigwedge^{\dim\mathfrak u}\mathfrak u$, inflate along $\overline{\mathfrak q}\to\mathfrak l$ and apply Lie induction followed by the left derived Bernstein functor in `Langlands.HarishChandra.GK`. The natural isomorphism `leftInductionIdentity` identifies its value in each degree with the coordinate construction. In the full-parabolic case evaluation on the regular Hecke bimodule gives the natural isomorphism with the identity in degree zero.

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs satisfying the compact restriction and coalgebra decomposition hypotheses of Bernstein induction, and let $\Pi$ denote the Bernstein functor. For each integer $j\ge0$ let $\mathsf L_j\Pi$ be its $j$th left derived functor. If $V$ is an algebraic module of the smaller pair and $P_\bullet\to V$ is a projective resolution, then $\mathsf L_j\Pi(V)$ is naturally isomorphic to $H_j(\Pi P_\bullet)$.

For a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$ with $H=L\cap K$, and an algebraic $(\mathfrak l,H)$-module $Z$, put $Z^\#=Z\otimes\det\mathfrak u$. Inflate $Z^\#$ to the opposite parabolic $\overline{\mathfrak q}$ by the Levi projection. The left-derived normalized cohomological induction in degree $j$ is
```math
L_j(Z)=\mathsf L_j\Pi\!\left(
U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})} Z^\#
\right).
```

**Proof plan.**

1. The categories of algebraic pair modules are abelian, and the Hecke construction gives enough projectives. The Bernstein functor is additive. The construction of left derived functors therefore applies, with the comparison isomorphism for every projective resolution.
2. Apply the left derived functor to the previously constructed determinant-twisted opposite induced module. The compact Levi restriction provides the homomorphism of algebraic pairs used in this application. $\square$

**Scope.** This gives the normalized left-derived construction. Its comparison with the right-derived Zuckerman construction and the transfer and positivity of the induced Hermitian form are outstanding. [Knapp–Vogan, Introduction, §5](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Corollary.** If the compact homomorphism is the identity, the normalized functor vanishes in every positive degree. This also applies to a proper Lie subalgebra.

**Proof.** The corresponding ordinary compact functor is naturally isomorphic to the identity. Consequently the ordinary compact functor preserves exactness in positive degrees of the chosen resolution. Its homology in those degrees vanishes. $\square$
