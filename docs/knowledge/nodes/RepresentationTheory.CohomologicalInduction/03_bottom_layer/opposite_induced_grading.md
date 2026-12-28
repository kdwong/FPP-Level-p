---
id: classical_fpp.opposite_induced_grading
title: Poincaré–Birkhoff–Witt grading of opposite parabolic induction
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.opposite_enveloping_comparison
- classical_fpp.opposite_enveloping_hermitian
- classical_fpp.rational_enveloping_projection
- classical_fpp.parabolic_deformation_direction
- classical_fpp.algebraic_induction_central_character
- classical_fpp.reductive_levi_tensor_polynomial
source:
  spans:
  - artifact: proof-classicalfpp-oppositeprimitivecentralexclusion
    locator: line 138, ClassicalFPP.ProperThetaStableParabolic.exists_inducingVector_in_oppositeInduced_submodule
lean:
  repository: fpp
  modules:
  - ClassicalFPP.OppositeInducedGrading
  - ClassicalFPP.OppositeInducedLeviPieces
  - ClassicalFPP.OppositeInducedPrimitive
  - ClassicalFPP.OppositePrimitiveCentralExclusion
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.isCompl_radical_oppositeParabolic
  - ClassicalFPP.ProperThetaStableParabolic.gradingInLevi
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInducedGradingCoordinates
  - ClassicalFPP.ProperThetaStableParabolic.finite_weightBoundedExponents
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInducedGradingCoordinates_locallyFinite
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInducedGrading
  - ClassicalFPP.ProperThetaStableParabolic.radicalEnvelopingPositive
  - ClassicalFPP.ProperThetaStableParabolic.radicalEnvelopingPositiveAction
  - ClassicalFPP.ProperThetaStableParabolic.radicalEnvelopingPositive_finite
  - ClassicalFPP.ProperThetaStableParabolic.exists_radicalEnvelopingPositive_weight_basis
  - ClassicalFPP.ProperThetaStableParabolic.radicalEnvelopingPositiveToInduced_intertwines
  - ClassicalFPP.ProperThetaStableParabolic.exists_radicalEnvelopingPositive_preimage_of_eigenvector
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInduced_grading_eq_iff
  - ClassicalFPP.ProperThetaStableParabolic.gradingInLevi_mem_center
  - ClassicalFPP.ProperThetaStableParabolic.exists_gradingInLevi_scalar_of_infinitesimalCharacter
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInduced_primitive
  - ClassicalFPP.ProperThetaStableParabolic.oppositePrimitive_radicalRootSum_absurd
  - ClassicalFPP.ProperThetaStableParabolic.oppositePrimitive_grade_eq_inducing
  - ClassicalFPP.ProperThetaStableParabolic.exists_inducingVector_in_oppositeInduced_submodule
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Poincaré–Birkhoff–Witt grading of opposite parabolic induction

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be an adapted $\theta$-stable parabolic subalgebra, and let $\overline{\mathfrak q}$ be its opposite. Let $T$ be the parabolic grading element in $\mathfrak l$, and let $V$ be an $\mathfrak l$-module on which $T$ acts by a scalar $s$. Regard $V$ as a module of $\overline{\mathfrak q}$ by letting the opposite nilradical act by zero. Write $M=U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}V$ and $j(v)=1\otimes v$. The Poincaré–Birkhoff–Witt coordinates from a basis of root vectors of $\mathfrak u$ diagonalize $T$ on $M$. The empty monomial has eigenvalue $s$, and every nonempty monomial has eigenvalue whose real part is strictly greater than $\operatorname{Re}s$. In particular, the $s$-eigenspace is exactly $j(V)$.

For each real bound $b$, there are only finitely many monomials whose real grading shift from $s$ is at most $b$. Indeed, each exponent is bounded separately because the real shift of each basis vector is strictly positive. If the Levi module $V$ has an infinitesimal character, the grading element acts on $V$ by a scalar. Every nonzero $U(\mathfrak g)$-submodule of $M$ contains a nonzero $T$-eigenvector annihilated by the opposite nilradical.

Suppose the ambient infinitesimal character has parameter $\nu=\lambda+(t+1)\rho(\mathfrak u)$, where $\lambda$ is weakly good and $t\geq 0$. A nonzero vector annihilated by the opposite nilradical cannot have a Levi central character whose pullback to the ambient center has parameter $\nu+\eta$, where $\eta$ is a nonzero sum of nilradical roots with nonnegative integral coefficients.

For $n\geq 0$, let $D_n$ be the span in $U(\mathfrak g)$ of products of between one and $n$ elements of $\mathfrak u$. The space $D_n$ is a finite-dimensional module for the adjoint action of $\mathfrak l$ and has a Cartan eigenbasis whose weights are nonempty sums of at most $n$ nilradical roots. The map $D_n\otimes_{\mathbb C}V\to M$ given by $a\otimes v\mapsto a j(v)$ is $\mathfrak l$-equivariant. Every grading eigenvector of $M$ with eigenvalue distinct from $s$ is in the image of this map for some $n$.

Assume that the Levi infinitesimal character of $V$ has parameter $\lambda+(t+2)\rho(\mathfrak u)$, including the determinant shift. Every nonzero grading eigenvector of $M$ annihilated by the opposite nilradical then lies in $j(V)$. In particular, every nonzero $U(\mathfrak g)$-submodule of $M$ meets $j(V)$ in a nonzero vector.

**Proof plan.**

1. The root space decomposition gives the vector space direct sum $\mathfrak g=\mathfrak u\oplus\overline{\mathfrak q}$. Choose a basis of $\mathfrak u$ consisting of root vectors and order it. The ordered monomials give a direct sum of copies of $V$ in the induced module.
2. If $x$ is a basis vector in the root space of $\beta$, then $[T,x]=\beta(T)x$ and $\operatorname{Re}\beta(T)>0$. For each ordered word, commuting $T$ through the factors therefore adds the sum of their root values to $s$. An ordered word of positive length has strictly positive total shift in real part, so only the empty word contributes to the $s$-eigenspace.
3. The grading element centralizes the Levi algebra, so it is central in the Levi enveloping algebra. In a nonzero submodule of $M$, take a nonzero vector with the smallest number of nonzero Poincaré–Birkhoff–Witt coordinates. Subtracting a scalar multiple of that vector from its image under $T$ eliminates at least one nonzero coordinate and leaves each zero coordinate zero. Minimality therefore gives a $T$-eigenvector.
4. Acting by a nonzero opposite-nilradical eigenvector of $\operatorname{ad}T$ strictly lowers the real part of the grading eigenvalue whenever the result is nonzero. There are finitely many eigenvalues of $\operatorname{ad}T$ with negative real part, so the decrease has a uniform positive lower bound. The real part of the grading eigenvalue is bounded below by $\operatorname{Re}s$. Hence successive nonzero applications eventually give a vector killed by every opposite-nilradical eigenvector. These eigenvectors span the opposite nilradical.
5. The relative central projection acts identically to the ambient center on every vector annihilated by the opposite nilradical. Thus the ambient character equals the pullback of the Levi central character when the vector is nonzero. A nonzero sum of nilradical roots changes the ambient character throughout the weakly good deformation ray, giving the contradiction.
6. The product of two finite-dimensional subspaces of the enveloping algebra has finite-dimensional span. Commuting a Levi element through a product replaces each factor by its bracket with that Levi element and preserves the length bound. On products of Cartan eigenvectors this same derivation formula adds their weights. Such products span $D_n$.
7. The inducing map intertwines the Levi actions. The derivation formula therefore makes multiplication on the inducing vectors equivariant for the tensor product action. An eigenvector of $T$ with eigenvalue distinct from $s$ has zero constant coordinate. Its finitely many other Poincaré–Birkhoff–Witt coordinates are products of bounded length acting on the inducing vectors, so their sum belongs to the image of $D_n\otimes_{\mathbb C}V$ for a sufficiently large $n$.
8. Suppose such a nonzero eigenvector $m$ annihilated by the opposite nilradical has eigenvalue distinct from $s$. Its preimage in $D_n\otimes V$ has an annihilating central polynomial for each Levi central element. Choose an ambient central element separating the inducing character from all shifts corresponding to the finitely many weights of $D_n$. The relative projection of this central element acts on $m$ by the unshifted ambient scalar. Its annihilating polynomial transported from $D_n\otimes V$ evaluates there to a product of nonzero differences, so it cannot annihilate $m$. Hence the eigenvalue is $s$ and $m\in j(V)$. Applying this conclusion to the primitive eigenvector in any nonzero submodule gives the intersection assertion. $\square$

**Scope.** The grading, central character obstruction, and submodule intersection assertion concern the opposite enveloping induction. The derived pairing and the positivity theorem require further arguments.
