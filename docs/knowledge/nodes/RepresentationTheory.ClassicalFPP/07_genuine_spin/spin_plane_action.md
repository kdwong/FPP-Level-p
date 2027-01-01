---
id: classical_fpp.spin_plane_action
title: Oriented spin planes and their infinitesimal actions
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_clifford_maps
source:
  spans:
  - artifact: proof-classicalfpp-spinplaneaction
    locator: line 151, ClassicalFPP.SpinClifford.halfRepresentation_plane_hasDerivAt
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinPlaneAction
  declarations:
  - ClassicalFPP.SpinClifford.PlaneFormula
  - ClassicalFPP.SpinClifford.exists_coordinatePlane
  - ClassicalFPP.SpinClifford.coordinatePlane
  - ClassicalFPP.SpinClifford.coordinatePlane_formula
  - ClassicalFPP.SpinClifford.coordinatePlane_continuous
  - ClassicalFPP.SpinClifford.coordinatePlane_vector_hasDerivAt
  - ClassicalFPP.SpinClifford.fullRepresentation_plane
  - ClassicalFPP.SpinClifford.fullRepresentation_plane_hasDerivAt
  - ClassicalFPP.SpinClifford.halfRepresentation_plane_hasDerivAt
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Oriented spin planes and their infinitesimal actions

**Statement.** For distinct orthonormal coordinates $e_i,e_j$, there is a continuous one-parameter subgroup $r_{ij}(t)$ of the actual compact spin group whose real Clifford value is

```math
r_{ij}(t)=\cos(t/2)\,1-\sin(t/2)e_ie_j.
```

Its defining action has derivative $v\mapsto v_je_i-v_ie_j$. On a complex Clifford module its action is

```math
\rho(r_{ij}(t))=\cos(t/2)\,1-\sin(t/2)c(e_i)c(e_j),
```

with derivative $-c(e_i)c(e_j)/2$. The same derivative formula holds on each half-spin space, viewed through its inclusion in the full spin space.

**Proof plan.**

1. Reuse the existing circular spin subgroup and its defining-action derivative, with parameter $-t/2$. Choose the canonical module topology on the real Clifford algebra.
2. Apply the existing real-to-complex Clifford homomorphism and differentiate the half-angle formula. Restriction to a normalized-volume eigenspace gives the half-spin formula. $\square$

**Scope.** The defining and spinor derivatives belong to the same actual one-parameter subgroup. Identification of these subgroups with the chosen global parabolic conventions and its principal-series action remains separate.
