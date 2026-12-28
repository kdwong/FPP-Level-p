---
id: classical_fpp.spin_residual
title: The residual half-spin equivalence
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_clifford_maps
source:
  spans:
  - artifact: proof-classicalfpp-spinresidualirreducible
    locator: line 96, ClassicalFPP.SpinClifford.residual_half_hom_finrank
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinResidual
  - ClassicalFPP.SpinResidualWords
  - ClassicalFPP.SpinResidualIrreducible
  declarations:
  - ClassicalFPP.SpinClifford.residualSpace
  - ClassicalFPP.SpinClifford.residualInclusion
  - ClassicalFPP.SpinClifford.residual_fixes_coordinate
  - ClassicalFPP.SpinClifford.residualHalfIntertwiner
  - ClassicalFPP.SpinClifford.residualHalfEquiv
  - ClassicalFPP.SpinClifford.residualHalfEquiv_apply_val
  - ClassicalFPP.SpinClifford.exists_residual_basisWord
  - ClassicalFPP.SpinClifford.residual_half_span
  - ClassicalFPP.SpinClifford.residual_half_irreducible
  - ClassicalFPP.SpinClifford.residual_half_end_finrank
  - ClassicalFPP.SpinClifford.residual_half_hom_finrank
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The residual half-spin equivalence

**Statement.** Let $E$ have positive even dimension, let $e_0$ be a unit coordinate, and let $M=\operatorname{Spin}(e_0^\perp)$ act through its natural inclusion in $\operatorname{Spin}(E)$. Multiplication by $e_0$ is an $M$-equivariant isomorphism $\Delta^\varepsilon\simeq\Delta^{-\varepsilon}$; its inverse is minus multiplication by $e_0$.

Both restrictions are irreducible. In finite dimension the spaces $\operatorname{End}_M(\Delta^\varepsilon)$ and $\operatorname{Hom}_M(\Delta^\varepsilon,\Delta^{-\varepsilon})$ each have dimension one.

**Proof plan.**

1. The included residual spin group fixes $e_0$. Apply covariance of Clifford multiplication and $c(e_0)^2=-1$.
2. Every even coordinate monomial avoiding $e_0$ belongs to the residual spin group. The existing volume–complement identity expresses the action of each remaining even monomial as a scalar multiple of a complementary monomial on a fixed half-spin space. Thus the residual spin operators span every endomorphism, proving irreducibility.
3. Apply the existing Schur lemma and transport composition through the half-spin equivalence. $\square$

**Scope.** The subgroup is the spin group of the actual perpendicular quadratic space. Irreducibility uses the full endomorphism realization of the complex Clifford algebra. The one-dimensionality assertions explicitly assume finite dimension. Identification with a chosen inducing representation remains separate.
