---
id: classical_fpp.left_cohomological_induction
title: Left derived Bernstein functors and normalized cohomological induction
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.bernstein_tensor
- classical_fpp.hecke_projectives
- classical_fpp.rational_determinant_twist
- classical_fpp.rational_induction_comparison
source:
  spans:
  - artifact: proof-classicalfpp-bernsteinderived
    locator: line 66, ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BernsteinDerived
  declarations:
  - ClassicalFPP.PairHecke.bernsteinDerived
  - ClassicalFPP.PairHecke.bernsteinDerived_isoResolution
  - ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Left derived Bernstein functors and normalized cohomological induction

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs satisfying the compact restriction and coalgebra decomposition hypotheses of Bernstein induction, and let $\Pi$ denote the Bernstein functor. For each integer $j\ge0$ let $\mathsf L_j\Pi$ be its $j$th left derived functor. If $V$ is an algebraic module of the smaller pair and $P_\bullet\to V$ is a projective resolution, then $\mathsf L_j\Pi(V)$ is naturally isomorphic to $H_j(\Pi P_\bullet)$.

For a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$ with $H=L\cap K$, and an algebraic $(\mathfrak l,H)$-module $Z$, put $Z^\#=Z\otimes\det\mathfrak u$. Inflate $Z^\#$ to the opposite parabolic $\overline{\mathfrak q}$ by the Levi projection. The left-derived normalized cohomological induction in degree $j$ is
$$
L_j(Z)=\mathsf L_j\Pi\!\left(
U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})} Z^\#
\right).
$$

**Proof plan.**

1. The categories of algebraic pair modules are abelian, and the Hecke construction gives enough projectives. The Bernstein functor is additive. The construction of left derived functors therefore applies, with the comparison isomorphism for every projective resolution.
2. Apply the left derived functor to the previously constructed determinant-twisted opposite induced module. The compact Levi restriction provides the homomorphism of algebraic pairs used in this application. $\square$

**Scope.** This gives the normalized left-derived construction. Its comparison with the right-derived Zuckerman construction and the transfer and positivity of the induced Hermitian form are outstanding. [Knapp–Vogan, Introduction, §5](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

