---
id: classical_fpp.opposite_enveloping_comparison
title: Opposite induction and the relative PBW projection
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.weakly_good_def
source:
  spans:
  - artifact: proof-classicalfpp-paraboliccomparison
    locator: line 44, ClassicalFPP.ProperThetaStableParabolic.existsUnique_oppositeEnvelopingComparison
lean:
  repository: fpp
  modules:
  - ClassicalFPP.OppositeParabolicRoots
  - ClassicalFPP.ParabolicPBWProjection
  - ClassicalFPP.ParabolicEnvelopingComparison
  - ClassicalFPP.ParabolicComparison
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.isCompl_parabolic_oppositeRadical
  - ClassicalFPP.ParabolicPBW.projection_left
  - ClassicalFPP.ParabolicPBW.projection_right_levi
  - ClassicalFPP.ParabolicPBW.projection_natural
  - ClassicalFPP.existsUnique_inducedToCoinduced
  - ClassicalFPP.ProperThetaStableParabolic.existsUnique_oppositeEnvelopingComparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite induction and the relative PBW projection

**Statement.** Fix the algebraic pair and the parabolic data of the proper weakly good realization predicate. Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic and let $\overline{\mathfrak q}=\mathfrak l\oplus\overline{\mathfrak u}$ be its opposite. For any $\mathfrak l$-module $V$, give $V$ the two parabolic actions obtained from the Levi projections. Write $U(\mathfrak a)$ for the universal enveloping algebra of a Lie algebra $\mathfrak a$. There is a unique $U(\mathfrak g)$-linear map
$$
U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}V
\longrightarrow
\operatorname{Hom}_{U(\mathfrak q)}(U(\mathfrak g),V)
$$
whose value on $1\otimes v$, evaluated at $u\in U(\mathfrak g)$, is $\pi(u)v$. Here $\pi$ is the projection onto $U(\mathfrak l)$ obtained from the multiplication isomorphism $U(\mathfrak q)\otimes U(\overline{\mathfrak u})\simeq U(\mathfrak g)$, the Levi quotient on the first factor, and the augmentation on the second. [Knapp–Vogan, Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Proof plan.**

1. The parabolic grading gives $\mathfrak g=\mathfrak q\oplus\overline{\mathfrak u}$ and shows that $\mathfrak l$ normalizes $\overline{\mathfrak u}$. Relative Poincaré–Birkhoff–Witt multiplication gives the indicated projection.

2. Multiplication on the left by $U(\mathfrak q)$ commutes with the projection through the Levi quotient. On the right, multiplication by a generator in $\overline{\mathfrak u}$ has zero projection. Commuting a Levi generator across $U(\overline{\mathfrak u})$ gives terms of zero augmentation, which proves the right covariance under the opposite Levi projection.

3. Thus $a\otimes v$ determines the map $u\mapsto\pi(ua)v$. The two covariance identities give $U(\mathfrak q)$-linearity in $u$ and compatibility with the tensor relations, respectively. The generators $1\otimes v$ determine uniqueness. $\square$

The projection commutes with a Lie algebra homomorphism that takes the parabolic and the opposite nilradical into their respective subalgebras and commutes with the Levi retractions. In ordered enveloping coordinates this follows from the functoriality of multiplication, the Levi retraction and the augmentation.

**Scope.** This comparison is at the enveloping-algebra level. Its rational and Hermitian refinements are recorded in the normalized comparison. [Normalized parabolic comparison](../04_hermitian_forms/normalized_hermitian_factorization.md)
