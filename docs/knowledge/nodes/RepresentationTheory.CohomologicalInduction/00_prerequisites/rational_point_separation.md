---
id: classical_fpp.rational_point_separation
title: Algebraic evaluation detects colinearity
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_comodule
source:
  spans:
  - artifact: proof-classicalfpp-rationalpointseparation
    locator: line 79, ClassicalFPP.RationalComodule.subcomoduleOfAlgebraicPoints
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalPointSeparation
  declarations:
  - ClassicalFPP.RationalComodule.algebraicPointsSeparate_of_reduced_finiteType
  - ClassicalFPP.RationalComodule.tensor_eq_of_algebraicPoints
  - ClassicalFPP.RationalComodule.colinear_of_algebraicPoints
  - ClassicalFPP.RationalComodule.subcomoduleOfAlgebraicPoints
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic evaluation detects colinearity

**Statement.** Suppose that $B$ is a reduced commutative algebra of finite type over $\mathbb C$. The $\mathbb C$-algebra homomorphisms $B\to\mathbb C$ distinguish the elements of $B$. If $B$ is a bialgebra, a linear map intertwining all evaluated actions on two right $B$-comodules is colinear. A subspace stable under all evaluated actions is a rational subcomodule.

**Proof plan.**

1. The algebra $B$ is Jacobson. If an element vanishes under every algebra homomorphism $B\to\mathbb C$, then it belongs to each maximal ideal, since each residue field is algebraic over $\mathbb C$. The intersection of the maximal ideals is the nilradical, which is zero by reducedness.
2. Apply linear functionals to the vector factor to see that evaluations on the coefficient factor also distinguish tensors. This proves the colinearity criterion. For a stable subspace, apply the criterion to the projection of its coaction to the tensor product of the quotient with $B$. Exactness of tensoring over $\mathbb C$ gives the subcomodule assertion. $\square$

**Scope.** The colinearity and stability criteria require only that the algebra homomorphisms separate elements. Reducedness and finite type give this property algebraically.
