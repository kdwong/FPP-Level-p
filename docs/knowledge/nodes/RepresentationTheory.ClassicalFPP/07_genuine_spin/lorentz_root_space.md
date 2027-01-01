---
id: classical_fpp.lorentz_root_space
title: Rank-one orthogonal roots and their half-sum
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-lorentzrootspace
    locator: line 184, ClassicalFPP.LorentzRankOne.positiveHalfSum_eq
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LorentzRankOne
  - ClassicalFPP.LorentzRootSpace
  declarations:
  - ClassicalFPP.LorentzRankOne.boost_mem
  - ClassicalFPP.LorentzRankOne.rotation_mem
  - ClassicalFPP.LorentzRankOne.boost_boost
  - ClassicalFPP.LorentzRankOne.boost_rotation
  - ClassicalFPP.LorentzRankOne.positiveRoot_weight
  - ClassicalFPP.LorentzRankOne.boost_eigen_iff
  - ClassicalFPP.LorentzRankOne.boostAdjoint_cubic
  - ClassicalFPP.LorentzRankOne.boostAdjoint_eigenvalue
  - ClassicalFPP.LorentzRankOne.rootSpaceEquiv
  - ClassicalFPP.LorentzRankOne.positiveSpace_finrank
  - ClassicalFPP.LorentzRankOne.positiveHalfSum_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rank-one orthogonal roots and their half-sum

**Statement.** In $\mathfrak{so}(n,1)$ use spatial coordinates $e_0,\ldots,e_{n-1}$ and time coordinate $t$. Put

```math
Y_j=e_jt^{\mathsf T}+te_j^{\mathsf T},\qquad
L_{ij}=e_ie_j^{\mathsf T}-e_je_i^{\mathsf T},\qquad H=Y_0.
```

For $j\ne0$, $[H,Y_j]=L_{0j}$, $[H,L_{0j}]=Y_j$, and $Z_j=(Y_j+L_{0j})/2$ has adjoint weight one. The adjoint action of $H$ satisfies $(\mathrm{ad}\,H)^3=\mathrm{ad}\,H$. Its eigenvalue-one space is isomorphic to $e_0^\perp\subset\mathbb R^n$ and has dimension $n-1$. Half the sum of positive adjoint eigenvalues, counted with root multiplicity, is $(n-1)/2$.

**Proof plan.**

1. Compute the brackets using the matrix units. The eigenvalue-one equation identifies a matrix uniquely by its boost column $v$, with $v_0=0$ and spatial part $e_0v^{\mathsf T}-ve_0^{\mathsf T}$.
2. The cubic identity restricts the possible eigenvalues to $0,1,-1$. Apply dimension of a coordinate hyperplane and sum the positive eigenvalues with their multiplicities. $\square$

**Scope.** The signs and root multiplicities are proved for the stated real matrix Lie algebra. The identification with the chosen global parabolic and its induced representation remains separate.
