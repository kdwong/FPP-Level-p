---
id: classical_fpp.opposite_enveloping_hermitian
title: Hermitian form on opposite parabolic induction
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.opposite_enveloping_comparison
- classical_fpp.parabolic_determinant_normalization
source:
  spans:
  - artifact: proof-classicalfpp-parabolicenvelopinghermitiandual
    locator: line 170, ClassicalFPP.ProperThetaStableParabolic.oppositeEnvelopingHermitianDualEquiv_form_generator
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicConjugation
  - ClassicalFPP.InducedSesquilinear
  - ClassicalFPP.ParabolicSesquilinear
  - ClassicalFPP.ParabolicHermitian
  - ClassicalFPP.HermitianDual
  - ClassicalFPP.ParabolicEnvelopingHermitianDual
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.gradingEigenspace_eq
  - ClassicalFPP.ProperThetaStableParabolic.projection_conjugation
  - ClassicalFPP.existsUnique_induced_sesquilinear
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeEnvelopingSesquilinear
  - ClassicalFPP.ProperThetaStableParabolic.oppositeEnvelopingPairing_ext
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeEnvelopingHermitian
  - ClassicalFPP.hermitianDualMap_intertwines_iff
  - ClassicalFPP.ProperThetaStableParabolic.oppositeEnvelopingHermitianDualEquiv
  - ClassicalFPP.ProperThetaStableParabolic.oppositeEnvelopingHermitianDualEquiv_intertwines
  - ClassicalFPP.ProperThetaStableParabolic.oppositeEnvelopingHermitianDualEquiv_form_generator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Hermitian form on opposite parabolic induction

**Statement.** Let $\mathfrak q$ and $\overline{\mathfrak q}$ be the two opposite parabolics with common Levi $\mathfrak l$. Write $\pi:U(\mathfrak g)\to U(\mathfrak l)$ for the relative Poincaré–Birkhoff–Witt projection. Let $\sigma$ be a Levi representation on $V$, and let $b$ be a Hermitian form on $V$ with $b(\sigma(X)v,w)=b(v,-\sigma(\overline X)w)$ for $X\in\mathfrak l$. Set $I=U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}V$ and $j(v)=1\otimes v$. Here $V$ has the opposite parabolic action through its Levi projection. There is an invariant Hermitian form $H$ on $I$ satisfying
```math
H(j(v),u\,j(w))=b(v,\sigma(\pi(u))w),\qquad
H(u x,y)=H(x,u^\dagger y).
```
The action $\sigma$ in the first formula denotes its extension to $U(\mathfrak l)$. The enveloping adjoint $u\mapsto u^\dagger$ extends $X\mapsto-\overline X$. The restriction of $H$ to $j(V)\times j(V)$ is $b$, and this restriction determines $H$ among invariant sesquilinear forms. The full conjugate-linear dual of $I$ is Lie-equivariantly isomorphic to enveloping coinduction from $\mathfrak q$ of the conjugate-linear dual of $V$. The isomorphism sends $f$ to the function $u\mapsto[v\mapsto f(u^\dagger j(v))]$, with the dual Levi action inflated along the Levi projection. Under this isomorphism the form $H$ gives the displayed Poincaré–Birkhoff–Witt coefficients on the inducing vectors. [Knapp–Vogan, Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Proof plan.**

1. The eigenspaces of the grading operator are the sums of the Cartan root spaces of the specified grade. Real conjugation negates the grading element and sends the $\lambda$-eigenspace to the $-\overline\lambda$-eigenspace. It exchanges the nilradicals and commutes with the two projections to the common Levi.
2. Apply the comparison from opposite induction to coinduction and evaluate at the enveloping unit. The adjoint of an opposite parabolic generator acts on this evaluation through the original parabolic. The Levi adjointness of $b$ therefore respects the balancing relations. Use the conjugate-linear dual with the enveloping adjoint to extend the resulting pairing to the whole induced module.
3. Relative Poincaré–Birkhoff–Witt multiplication expresses the second argument in terms of products from the original parabolic and the opposite nilradical. Transfer the parabolic factor to the first argument by the adjoint. Both factors then act on inducing vectors through the opposite parabolic. This proves uniqueness from the restriction. The conjugate transpose has the same restriction and is invariant, so uniqueness proves Hermitian symmetry.
4. Restrict a conjugate-linear functional to the inducing space and apply the enveloping coinduction adjunction. The enveloping span of the inducing vectors gives injectivity. Extend the evaluation pairing on the inducing vectors to all of opposite induction by the adjoint identity. Evaluation of this pairing on a fixed coinduced vector supplies a preimage of that vector.

**Scope.** The declarations establish the form at the enveloping-algebra level, with the displayed Levi adjointness hypothesis. The application of the determinant twist is supplied by [[node:classical_fpp.determinant_hermitian_adjoint|Hermitian adjointness after the determinant twist]]. Restriction of the dual isomorphism to the rational Hermitian dual, the derived comparison, and positivity in the weakly good range remain to be established.
