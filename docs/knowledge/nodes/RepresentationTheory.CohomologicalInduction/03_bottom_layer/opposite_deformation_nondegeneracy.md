---
id: classical_fpp.opposite_deformation_nondegeneracy
title: Nondegeneracy on the weakly good deformation ray
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.parabolic_deformation_direction
- classical_fpp.opposite_induced_grading
- classical_fpp.algebraic_induction_central_character
- classical_fpp.parabolic_determinant_normalization
source:
  spans:
  - artifact: proof-classicalfpp-oppositerhohermitiannondegenerate
    locator: line 88, ClassicalFPP.ProperThetaStableParabolic.exists_nondegeneratePolynomialOppositeHermitianFamily
lean:
  repository: fpp
  modules:
  - ClassicalFPP.DeterminantTwistInfinitesimalCharacter
  - ClassicalFPP.ParabolicPolynomialHermitianFamily
  - ClassicalFPP.OppositeRhoHermitianNondegenerate
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.exists_leviRhoTwist_cartanCharacter
  - ClassicalFPP.ProperThetaStableParabolic.normalizedRhoTwist_eq_characterTwist
  - ClassicalFPP.ProperThetaStableParabolic.exists_polynomialOppositeHermitianFamily_with_restriction
  - ClassicalFPP.ProperThetaStableParabolic.oppositeEnvelopingForm_nondegenerate_of_intersection
  - ClassicalFPP.ProperThetaStableParabolic.exists_inducingVector_in_oppositeRhoDeformation_submodule
  - ClassicalFPP.ProperThetaStableParabolic.exists_nondegeneratePolynomialOppositeHermitianFamily
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nondegeneracy on the weakly good deformation ray

**Lemma.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be an adapted $\theta$-stable parabolic subalgebra with opposite $\overline{\mathfrak q}$. Let $Z$ be an algebraic Levi pair module with weakly good infinitesimal character parameter $\lambda$ and a nondegenerate Lie-invariant Hermitian form $b$. For $t\in\mathbb R$, let $Z_t$ have the original vector space with the Levi Lie action twisted by the nilradical determinant and by $t$ times the half-trace of the Levi action on $\mathfrak u$. Put
```math
 I_t=U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z_t,
 \qquad j_t(v)=1\otimes v,
```
where the opposite nilradical acts trivially on $Z_t$. There are invariant Hermitian forms $H_t$ on $I_t$ with $H_t(j_t(v),j_t(w))=b(v,w)$. The forms $H_t$ are nondegenerate for every $t\geq 0$. Given $a,d\in U(\mathfrak g)$ and $v,w\in Z$, the function $t\mapsto\mathrm{Re}\,H_t(aj_t(v),dj_t(w))$ is polynomial.

**Proof.** The opposite enveloping form has the stated restriction and polynomial dependence. The determinant contributes twice the half-trace. The Levi coefficient therefore has parameter $\lambda+(t+2)\rho(\mathfrak u)$, with $\rho(\mathfrak u)$ the half-sum of the roots of $\mathfrak u$. Translation by the half-trace character transports the Levi Cartan projection witness to this parameter. For $t\geq 0$, every nonzero enveloping submodule of $I_t$ meets $j_t(Z)$ in a nonzero vector. The left radical of $H_t$ is an enveloping submodule by invariance. If the left radical were nonzero, the intersection would give a nonzero $v\in Z$ with $b(v,w)=0$ for every $w\in Z$. This contradicts nondegeneracy of $b$. Hermitian symmetry gives vanishing of the right radical. $\square$

**Scope.** The nondegeneracy assertion concerns the opposite enveloping modules along the real deformation. The form on cohomology requires the derived pairing.
