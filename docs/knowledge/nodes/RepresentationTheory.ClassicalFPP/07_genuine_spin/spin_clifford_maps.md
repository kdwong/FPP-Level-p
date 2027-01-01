---
id: classical_fpp.spin_clifford_maps
title: Equivariant Clifford multiplication and tensor inclusion
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_representations
source:
  spans:
  - artifact: proof-classicalfpp-spinplaneweights
    locator: line 33, ClassicalFPP.SpinClifford.planeWeight_eigenvalue
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinClifford
  - ClassicalFPP.SpinCovariance
  - ClassicalFPP.SpinPlaneWeights
  declarations:
  - ClassicalFPP.SpinClifford.multiplication_anticommutator
  - ClassicalFPP.SpinClifford.contraction_inclusion
  - ClassicalFPP.SpinClifford.halfMultiplication_bijective
  - ClassicalFPP.SpinClifford.multiplication_covariant
  - ClassicalFPP.SpinClifford.inclusion_covariant
  - ClassicalFPP.SpinClifford.halfContractionIntertwiner
  - ClassicalFPP.SpinClifford.halfInclusionIntertwiner
  - ClassicalFPP.SpinClifford.halfContractionIntertwiner_surjective
  - ClassicalFPP.SpinClifford.halfInclusionIntertwiner_injective
  - ClassicalFPP.SpinClifford.rotation_square
  - ClassicalFPP.SpinClifford.planeWeightOperator_square
  - ClassicalFPP.SpinClifford.planeWeight_eigenvalue
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Equivariant Clifford multiplication and tensor inclusion

**Statement.** Clifford multiplication satisfies

```math
c(v)c(w)+c(w)c(v)=-2\langle v,w\rangle\,1.
```

For an orthonormal basis $(e_j)_{j=1}^n$, define $\iota(s)=\sum_j e_j\otimes c(e_j)s$ and $m(v\otimes s)=c(v)s$. Then $m\iota=-n\,1$. Both maps intertwine the actual compact spin actions. In positive even dimension multiplication reverses chirality, $m:E_{\mathbb C}\otimes\Delta^\varepsilon\to\Delta^{-\varepsilon}$ is surjective, and $\iota:\Delta^\varepsilon\to E_{\mathbb C}\otimes\Delta^{-\varepsilon}$ is injective.

**Proof plan.**

1. Apply the universal Clifford relation and the existing normalized-volume identities.
2. Use the spin conjugation formula for multiplication. Orthogonality of the defining representation proves equivariance of the explicit tensor sum. Multiplication by any unit coordinate has inverse minus that multiplication. $\square$

**Scope.** The formulas specify both chiralities and the coefficients of the canonical inclusion. They do not identify the inducing-fibre projections or the differential action in a principal series.

For distinct coordinate axes, put $R_{ij}=-c(e_i)c(e_j)/2$. The operator $iR_{ij}$ has square $1/4$ and every eigenvalue is $1/2$ or $-1/2$. Identification of these coordinate-plane operators with the chosen compact Cartan remains separate.
