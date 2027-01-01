---
id: classical_fpp.rational_hermitian_dual
title: The rational Hermitian dual of an algebraic pair module
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.real_coordinate_conjugation
- classical_fpp.rational_restricted_dual
- classical_fpp.rational_pair_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-pairhermitiandualfunctor
    locator: line 82, ClassicalFPP.Representations.restrictedHermitianDualFunctor
  - artifact: proof-classicalfpp-pairinvarianthermitiandual
    locator: ClassicalFPP.Representations.exists_invariantHermitianForm_of_restrictedPairing
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ConjugateComodule
  - ClassicalFPP.PairHermitianDual
  - ClassicalFPP.RationalHermitianForm
  - ClassicalFPP.PairInvariantHermitianDual
  - ClassicalFPP.PairHermitianDualFunctor
  declarations:
  - ClassicalFPP.RationalComodule.conjugateCoaction
  - ClassicalFPP.RationalComodule.conjugateCoaction_atPoint
  - ClassicalFPP.PairConjugation
  - ClassicalFPP.Representations.conjugateModule
  - ClassicalFPP.Representations.restrictedHermitianDual
  - ClassicalFPP.Representations.restrictedHermitianEvaluation_injective
  - ClassicalFPP.Representations.restrictedHermitianDual_action_apply
  - ClassicalFPP.Representations.restrictedHermitianDual_atPoint
  - ClassicalFPP.Representations.restrictedHermitianLift
  - ClassicalFPP.Representations.restrictedHermitianLift_evaluation
  - ClassicalFPP.Representations.formToRestrictedHermitianDual
  - ClassicalFPP.Representations.formToRestrictedHermitianDual_evaluation
  - ClassicalFPP.Representations.formToRestrictedHermitianDual_injective
  - ClassicalFPP.Representations.exists_invariantHermitianForm_of_dualMap
  - ClassicalFPP.Representations.exists_invariantHermitianForm_of_dualIso
  - ClassicalFPP.Representations.exists_invariantHermitianForm_of_restrictedPairing
  - ClassicalFPP.Representations.conjugateFunctor
  - ClassicalFPP.Representations.restrictedHermitianDualFunctor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The rational Hermitian dual of an algebraic pair module

**Statement.** Let $V$ be a module for an algebraic pair over a complex coordinate Hopf algebra whose complex points separate its elements. Suppose that the coordinate algebra and Lie algebra carry compatible real-form conjugations. Compatibility means that conjugation intertwines the adjoint action at conjugate complex points and commutes with the Lie inclusion on conjugated tangent vectors. Let $\overline V$ carry the conjugate scalar action and the pair actions evaluated at conjugate arguments. The rational Hermitian dual $V^h$ is the ordinary restricted dual of $\overline V$. Evaluation embeds $V^h$ into the space of all conjugate-linear functionals on $V$, and the actions are given by
```math
(xf)(v)=-f(\bar x v),\qquad (pf)(v)=f(\bar p^{-1}v).
```
Every linear map from a rational comodule to the space of all conjugate-linear functionals which intertwines the indicated point actions lifts to a comodule homomorphism into $V^h$. The lift is unique by injectivity of evaluation. An invariant sesquilinear form $H$ on $V$ induces a pair homomorphism $v\mapsto H(-,v)$ into $V^h$. Here invariance under the points means $H(\bar p u,pv)=H(u,v)$ for every complex point $p$, in addition to the infinitesimal invariance $H(xu,v)=H(u,-\bar x v)$. The homomorphism is injective when $H$ is nondegenerate. Conjugation and ordinary restricted duality compose to make $V\mapsto V^h$ a contravariant functor. If $V$ is irreducible and admits a nonzero pair homomorphism $V\to V^h$, then it admits a nondegenerate invariant Hermitian form.

More generally, let $W$ be a complex vector space, let $j:W\to V$ be linear, and let $b$ be a Hermitian form on $W$. If a pair homomorphism $f:V\to V^h$ satisfies $f(jy)(jx)=b(x,y)$ for all $x,y\in W$, then there exists an invariant Hermitian form $H$ on $V$ with $H(jx,jy)=b(x,y)$ for all $x,y\in W$.

**Proof plan.**

1. Conjugate the given coaction simultaneously on the vector and coordinate factors. Evaluation at a point $p$ gives the original point action at $\bar p$. The formula for conjugating a tangent functional gives the differentiated action on $\overline V$. The compatibility of conjugation with the adjoint action gives covariance.
2. Ordinary restricted duality of the conjugate module then yields the two displayed formulas. Precomposition by the inverse of the canonical conjugate-linear identification $V\to\overline V$ turns the lifting problem into ordinary restricted dual lifting.
3. The point invariance of $H$ gives the required equivariance for the lift of $v\mapsto H(-,v)$. Infinitesimal invariance and injectivity of evaluation show that the lift is a Lie algebra homomorphism. If $H$ is nondegenerate, evaluation of the lift has trivial kernel.
4. For a nonzero map $f\colon V\to V^h$, write $f^{\mathrm t}$ for the map obtained by exchanging the arguments of the pairing and conjugating its values. Either $f+f^{\mathrm t}$ is nonzero and fixed by transposition, or $f^{\mathrm t}=-f$ and $\mathrm i f$ is nonzero and fixed by transposition. Evaluation of the fixed map gives an invariant Hermitian form. Its radical is the kernel of that map, which is zero by irreducibility. $\square$

For the extension assertion, set $k=\frac12(f+f^{\mathrm t})$. This map is fixed by transposition, so $H(u,v)=k(v)(u)$ is invariant and Hermitian. On the prescribed image,
```math
H(jx,jy)=\tfrac12\bigl(b(x,y)+\overline{b(y,x)}\bigr)=b(x,y).
```

**Scope.** This is the construction in degree zero for a pair with compatible real-form conjugations. It gives the rational dual and the map associated with an invariant form. The extension assertion converts a proved restriction identity for a dual pairing into an invariant Hermitian form retaining the prescribed restriction; it does not assert nondegeneracy.
