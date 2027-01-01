---
id: classical_fpp.opposite_pair_irreducibility
title: Irreducibility of opposite parabolic induction in the weakly good range
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.opposite_induced_grading
- classical_fpp.rational_induction_comparison
- classical_fpp.rational_determinant_twist
source:
  spans:
  - artifact: proof-classicalfpp-normalizedoppositeirreducibility
    locator: line 58, ClassicalFPP.ProperThetaStableParabolic.determinantPowerOppositeInduced_isIrreducible
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairTwistIrreducibility
  - ClassicalFPP.OppositeComparisonInjectivity
  - ClassicalFPP.OppositePairIrreducibility
  - ClassicalFPP.NormalizedOppositeIrreducibility
  declarations:
  - ClassicalFPP.Representations.isIrreducible_twistCharacter
  - ClassicalFPP.ProperThetaStableParabolic.rationalComparison_injective
  - ClassicalFPP.ProperThetaStableParabolic.exists_injective_normalizedRationalComparison
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInducedPair_isIrreducible_of_intersection
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInducedPair_isIrreducible_of_weaklyGood
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeInduced_isIrreducible
  - ClassicalFPP.ProperThetaStableParabolic.determinantPowerOppositeInduced_isIrreducible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Irreducibility of opposite parabolic induction in the weakly good range

**Lemma.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be an adapted $\theta$-stable parabolic subalgebra with opposite $\overline{\mathfrak q}$. Let $\rho(\mathfrak u)$ be the half-sum of the roots of $\mathfrak u$. Suppose that $\lambda$ is weakly good for $\mathfrak q$ and that $t\geq 0$. If $V$ is an irreducible algebraic Levi pair module of infinitesimal character $\lambda+(t+2)\rho(\mathfrak u)$, the opposite induced pair module
```math
U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})} V
```
is irreducible. Here the opposite nilradical acts by zero on $V$. Twisting an irreducible pair module by a one-dimensional algebraic character also preserves irreducibility. In particular, for an irreducible Levi pair module of infinitesimal character $\lambda$, normalized opposite induction and its deformations by nonnegative integral powers of the nilradical determinant are irreducible.

**Proof.** Let $W$ be a nonzero algebraic pair submodule of the opposite induced module. As a $U(\mathfrak g)$-submodule, $W$ meets the inducing image nontrivially by the submodule intersection theorem. The inverse image of $W$ under $v\mapsto 1\otimes v$ is the kernel of the rational map from $V$ to the quotient by $W$. It is stable under the Levi Lie algebra since the inducing map intertwines the Levi action. Irreducibility of $V$ implies that $W$ contains the entire inducing image. That image generates the induced module over $U(\mathfrak g)$.

For the twist, multiplication of the matrix coefficients by the inverse character recovers the original rational coaction. Subtracting the scalar differential of the character recovers the original Lie action. Thus any submodule for the twisted pair actions is stable under the original actions. The normalized coefficient at the $n$-th determinant twist has infinitesimal character $\lambda+2(n+1)\rho(\mathfrak u)$. Apply the first assertion at $t=2n$. $\square$

**Lemma.** The normalized comparison from opposite induction to rational parabolic coinduction is injective for an irreducible weakly good inducing module.

**Proof.** Evaluation of the comparison on the inducing image is the identity after applying the coinduction counit. The comparison is therefore nonzero. Its kernel is an algebraic pair submodule, so irreducibility of opposite induction forces the kernel to be zero. $\square$
