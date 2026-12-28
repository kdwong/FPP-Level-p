---
id: classical_fpp.determinant_hermitian_adjoint
title: Hermitian adjointness after the determinant twist
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.opposite_enveloping_hermitian
- classical_fpp.parabolic_determinant_normalization
source:
  spans:
  - artifact: proof-classicalfpp-parabolichermitiannondegenerate
    locator: line 66, ClassicalFPP.ProperThetaStableParabolic.exists_nondegenerateNormalizedOppositeHermitian
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AdjointTrace
  - ClassicalFPP.ParabolicDeterminantAdjoint
  - ClassicalFPP.ParabolicHermitianNondegenerate
  declarations:
  - ClassicalFPP.trace_eq_conj_of_adjoint
  - ClassicalFPP.ProperThetaStableParabolic.trace_radicalAction_levi_conjugation
  - ClassicalFPP.ProperThetaStableParabolic.leviDeterminantTwist_adjoint
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedOppositeEnvelopingHermitian
  - ClassicalFPP.ProperThetaStableParabolic.exists_nondegenerateNormalizedOppositeHermitian
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Hermitian adjointness after the determinant twist

**Statement.** Let $\tau(X)=\operatorname{tr}(\operatorname{ad}X|_{\mathfrak u})$ for $X$ in the common Levi of the two opposite parabolics. Then $\tau(\overline X)=-\overline{\tau(X)}$. If $b$ satisfies $b(\sigma(X)v,w)=b(v,-\sigma(\overline X)w)$, it also satisfies this identity for $\sigma(X)+\tau(X)\operatorname{id}$. Accordingly the determinant-twisted Levi action has the invariant Hermitian form on opposite enveloping induction constructed by the relative Poincaré–Birkhoff–Witt projection. When the induced enveloping module is simple and the Levi form is nonzero, the resulting form is nondegenerate. [Knapp–Vogan, Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Proof plan.**

1. Let $H$ be the grading element and let $\kappa$ be the Killing form. Invariance of $\kappa$ makes the $\lambda$-eigenspace of $\operatorname{ad}H$ orthogonal to the $\mu$-eigenspace when $\lambda+\mu\ne0$. In particular the negative nilradical is orthogonal to the opposite parabolic.
2. On the positive nilradical put $b_{\mathfrak u}(v,w)=\kappa(\overline v,w)$. If $b_{\mathfrak u}(v,w)=0$ for every $w$ in that nilradical, then $\overline v$ pairs to zero with both the positive nilradical and the opposite parabolic. Their sum is the ambient Lie algebra, so the nondegeneracy of $\kappa$ gives $v=0$. Killing invariance makes the actions of $X$ and $-\overline X$ on $\mathfrak u$ adjoint for $b_{\mathfrak u}$.
3. For any left-separating sesquilinear form in finite dimension, adjoint endomorphisms have conjugate traces. To see this, use coordinate conjugation in a basis to identify the conjugated first action with the linear dual of the second. Conjugating the coefficients conjugates the trace, and linear duality preserves it. The resulting identity for $\tau$ gives adjointness of the scalar twist and hence of the twisted Levi action.
4. The induced form restricts to the Levi form on the inducing copy of the coefficient space, so it is nonzero. Adjointness makes its radical an enveloping submodule, which is zero by simplicity.

**Scope.** The normalized Hermitian form is established at the enveloping-algebra level. Rational compact equivariance of the comparison and the induced form, the derived comparison, and weakly good positivity remain to be established.
