---
id: classical_fpp.spin_residual_coordinates
title: The ordered residual quadratic space and Spin group
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_residual
source:
  spans:
  - artifact: proof-classicalfpp-spinorderedrealcoordinates
    locator: line 32, ClassicalFPP.SpinClifford.coordinateComplexification
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CoordinateHyperplane
  - ClassicalFPP.SpinResidualCoordinates
  - ClassicalFPP.SpinResidualVolumeTransport
  - ClassicalFPP.SpinOrderedCoordinates
  - ClassicalFPP.SpinOrderedRealCoordinates
  declarations:
  - ClassicalFPP.coordinateHyperplaneIsometry
  - ClassicalFPP.coordinateHyperplaneEquiv_symm_basis
  - ClassicalFPP.coordinateHyperplaneOrder
  - ClassicalFPP.SpinClifford.residualCoordinateIsometry
  - ClassicalFPP.SpinClifford.residualCoordinateSpinEquiv
  - ClassicalFPP.SpinClifford.residualCoordinateSpinHomeomorph
  - ClassicalFPP.SpinClifford.residualComplexCliffordMap_basis
  - ClassicalFPP.SpinClifford.coordinate_residualCoordinateAction
  - ClassicalFPP.SpinClifford.residualComplexCliffordMap_orderedBasis
  - ClassicalFPP.SpinClifford.residualComplexCliffordMap_volume
  - ClassicalFPP.SpinClifford.volume_residualCoordinateAction
  - ClassicalFPP.SpinClifford.coordinateCliffordMap_volume
  - ClassicalFPP.SpinClifford.coordinateEvenCliffordEquiv_volume
  - ClassicalFPP.SpinClifford.coordinateRealSpinEquiv
  - ClassicalFPP.SpinClifford.coordinateComplexification
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordered residual quadratic space and Spin group

**Theorem.** Let $R$ be a commutative ring, let $I$ be a finite ordered set, fix $i_0\in I$, and give $J=I\setminus\{i_0\}$ the induced order. For $w:I\to R$, put

```math
Q_w(x)=\sum_{i\in I}w_i x_i^2,\qquad
H=\{x\in R^I:x_{i_0}=0\}.
```

Restriction $H\to R^J$ is a linear isometry for $Q_w|_H$ and $\sum_{j\in J}w_jx_j^2$. Its inverse extends a vector by zero on the fixed axis and sends each standard basis vector $e_j$ to the original ambient vector $e_j$. The complementary coordinates admit the increasing enumeration $\mathrm{Fin}(|I|-1)\xrightarrow{\sim}J$.

For $R=\mathbb R$ and $w_i=-1$, this isometry induces an isomorphism of the actual groups

```math
\mathrm{Spin}(\mathbb R^J)\xrightarrow{\sim}\,\mathrm{Spin}(H).
```

The isomorphism is a homeomorphism for the topologies inherited from the canonical vector-space topologies on the Clifford algebras. Write $c_J(v)$ for the canonical Clifford generator associated with $v\in\mathbb C^J$, and similarly for $I$. Over $\mathbb C$, extension by zero induces a Clifford algebra homomorphism satisfying

```math
c_J(e_j)\longmapsto c_I(e_j).
```

Consequently, restriction of any given ambient Clifford action retains its original coordinate operators on $J$.

Put $d=|J|$ and define the normalized volume by

```math
\Omega_J=i^{d(d+1)/2}\prod_{j\in J}^{\mathrm{increasing}}c_J(e_j).
```

The same homomorphism sends $\Omega_J$ to $i^{d(d+1)/2}\prod_{j\in J}^{\mathrm{increasing}}c_I(e_j)$. Thus the normalized volume of the restricted action is exactly the original residual-volume operator.

The increasing enumeration $\mathrm{Fin}(d)\simeq J$ also induces an isomorphism of actual real Spin groups and preserves normalized volume in the full and even Clifford algebras. The real and complex relabellings commute with complexification.

**Proof.** Restriction and extension by zero are inverse linear maps. The omitted summand in $Q_w$ vanishes on $H$, which proves the isometry assertion. The increasing enumeration is the standard order isomorphism for a finite ordered subset.

An isometry and its inverse induce inverse Clifford algebra homomorphisms and inverse homomorphisms on the Spin groups. These maps are continuous because the underlying Clifford algebra maps are linear in finite dimension. The complex Clifford map sends each generating basis vector to its original ambient basis vector by the defining property of the Clifford algebra. The induced order on $J$ is the ambient order, so the entire ordered product is preserved. The phase depends only on $|J|$ and is therefore preserved as well. The same argument applies to an increasing relabelling. Real and complex relabellings commute with complexification because both homomorphisms agree on all generators. Composition with the given ambient action proves the asserted operator identities. $\square$

**Scope.** The original residual quadratic space, Spin group, coordinate order, ambient Clifford generators, and normalized volume are retained. The signed highest-weight identification remains separate.
