---
id: classical_fpp.spin_highest_weights
title: Signed highest weights of the original half-spin modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_representations
- classical_fpp.spin_cover_smooth
- classical_fpp.spin_residual_coordinates
- classical_fpp.spin_residual_axis_action
source:
  spans:
  - artifact: proof-classicalfpp-spinresidualhighestweights
    locator: line 88, ClassicalFPP.SpinClifford.exists_residualAxis_signedHighestWeight
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinHighestWeights
  - ClassicalFPP.SpinResidualHighestWeights
  declarations:
  - ClassicalFPP.SpinClifford.halfSpinWeight_coordinate
  - ClassicalFPP.SpinClifford.evenAction_signedHighestWeight
  - ClassicalFPP.SpinClifford.halfRepresentation_signedHighestWeight
  - ClassicalFPP.SpinClifford.orderedResidualAxisEvenAction
  - ClassicalFPP.SpinClifford.orderedResidualAxisEvenAction_surjective
  - ClassicalFPP.SpinClifford.orderedResidualAxisEvenAction_volume
  - ClassicalFPP.SpinClifford.orderedResidualAxisEvenAction_representation
  - ClassicalFPP.SpinClifford.residualAxis_signedHighestWeight
  - ClassicalFPP.SpinClifford.exists_residualAxis_signedHighestWeight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Signed highest weights of the original half-spin modules

**Theorem.** Let $r\ge1$, let $E=\mathbb R^{2r}$ have its ordered standard orthonormal basis, and let $X$ be a finite-dimensional complex vector space. Suppose that

```math
c:\mathrm{Cl}(E_{\mathbb C},-\langle\ ,\ \rangle)
\xrightarrow{\sim}\,\mathrm{End}_{\mathbb C}(X)
```

is an algebra isomorphism. Put

```math
\Omega=i^{1+\cdots+2r}c(e_1)\cdots c(e_{2r}),\qquad
X_\varepsilon=\ker(\Omega-\varepsilon),\quad\varepsilon\in\{1,-1\}.
```

Use the actual compact Spin cover and oriented consecutive coordinate planes. Let $\epsilon_j$ denote the $j$-th rotation-weight coordinate and choose positive roots $\epsilon_i\pm\epsilon_j$ for $i<j$. The original half-spin representation on $X_\varepsilon$ has highest weight

```math
\left(\tfrac12,\ldots,\tfrac12,\tfrac\varepsilon2\right).
```

The same conclusion holds for every nonzero finite-dimensional module with surjective even Clifford action and normalized-volume scalar $\varepsilon$.

Furthermore, let $Y\ne0$ be a finite-dimensional complex module for the Clifford algebra of an ordered negative coordinate space of dimension $2r+1$, with surjective even action. Fix a coordinate $f_j$, put $P=-ic(f_j)$, and let $R$ be the normalized Clifford volume of its ordered orthogonal complement. Let $\kappa\in\{1,-1\}$ be the uniquely determined sign satisfying $R=\kappa P$. For each $\varepsilon\in\{1,-1\}$, the original residual Spin representation on $Y_\varepsilon=\ker(P-\varepsilon)$ has highest weight

```math
\left(\tfrac12,\ldots,\tfrac12,\tfrac{\kappa\varepsilon}2\right)
```

in the induced increasing coordinate order. Every original axis sign has such a highest-weight label.

**Proof.** The even Clifford action on $X_\varepsilon$ is surjective and has normalized-volume scalar $\varepsilon$. A surjective even action gives a genuine irreducible representation of the actual compact Spin cover, with coordinate-plane weights bounded in absolute value by $\tfrac12$. The classification of these representations identifies the module with the half-spin representation having the same scalar on the ordered product of consecutive half turns. This scalar is determined by normalized volume and therefore fixes the last-coordinate sign. Transporting the existing half-spin highest-weight vector gives the displayed weight.

On each original residual axis eigenspace, the even Clifford action is surjective, its normalized-volume scalar is $\kappa\varepsilon$, and its real Spin action equals the original residual action. Increasing coordinate relabelling preserves normalized volume and commutes with complexification. Applying the preceding assertion proves the residual formula. Since $(\kappa\varepsilon)^2=1$, both possible scalar signs have their corresponding highest-weight labels. $\square$

**Scope.** The original Clifford actions, volume eigenspaces, axis eigenspaces, and actual residual Spin actions are retained. The full representation-theoretic norm comparisons and principal-series differential comparison remain separate.
