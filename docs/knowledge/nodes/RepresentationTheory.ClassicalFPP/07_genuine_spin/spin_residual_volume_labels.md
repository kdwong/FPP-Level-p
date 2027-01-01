---
id: classical_fpp.spin_residual_volume_labels
title: Residual spin volumes and fibre labels
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_representations
- classical_fpp.spin_odd_branching
- classical_fpp.spin_full_transition
source:
  spans:
  - artifact: proof-classicalfpp-spinvolumemultiplicity
    locator: line 79, ClassicalFPP.SpinClifford.spectatorAxisProjection_residualVolume
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinResidualVolume
  - ClassicalFPP.SpinVolumeScalar
  - ClassicalFPP.SpinResidualVolumeLabels
  - ClassicalFPP.SpinVolumeExtension
  - ClassicalFPP.SpinVolumeMultiplicity
  declarations:
  - ClassicalFPP.SpinClifford.coordinateSubsetVolume_sq
  - ClassicalFPP.SpinClifford.residualVolumePhase_sq
  - ClassicalFPP.SpinClifford.axisInvolution_mul_volume
  - ClassicalFPP.SpinClifford.residualVolume_eq_axis_mul_volume
  - ClassicalFPP.SpinClifford.exists_volume_scalar
  - ClassicalFPP.SpinClifford.ambientVolumeSign_unique
  - ClassicalFPP.SpinClifford.residualVolume_eq_spinOperator
  - ClassicalFPP.SpinClifford.residualVolume_eigenspace_eq_axis
  - ClassicalFPP.SpinClifford.axisSubrepresentation_eq_residualVolume
  - ClassicalFPP.SpinClifford.axisProjectionIntertwiner_residualVolume
  - ClassicalFPP.SpinClifford.exists_residualVolume_fibre_character
  - ClassicalFPP.SpinClifford.odd_residualVolume_irreducible
  - ClassicalFPP.SpinClifford.gradeTwistedAction_representation
  - ClassicalFPP.SpinClifford.residualVolume_gradeTwistedAction
  - ClassicalFPP.SpinClifford.ambientVolumeSign_gradeTwistedAction
  - ClassicalFPP.SpinClifford.residualVolume_eq_smul_axis_of_scalar
  - ClassicalFPP.SpinClifford.fullEndTransition_spectatorAction
  - ClassicalFPP.SpinClifford.spectatorAxisProjection_residualVolume
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Residual spin volumes and fibre labels

**Theorem.** Let $I$ be a finite ordered set of cardinality $2r+1$, let $(e_i)_{i\in I}$ be its standard orthonormal coordinate basis, and let $c$ be a complex Clifford action on a complex vector space $X$, with $c(e_i)^2=-1$. Fix $i_0\in I$ and give $J=I\setminus\{i_0\}$ the induced order. All products below are taken in increasing order. Put $\ell_m=1+\cdots+m$ and

```math
\Omega=i^{\ell_{2r+1}}\prod_{i\in I}c(e_i),\qquad
\Omega_J=i^{\ell_{2r}}\prod_{j\in J}c(e_j),\qquad P=-ic(e_{i_0}).
```

Define $q\in\{\pm1\}$ by

```math
e_{i_0}\wedge\bigwedge_{j\in J}e_j=q\bigwedge_{i\in I}e_i.
```

Then $P^2=\Omega^2=\Omega_J^2=1$ and

```math
\Omega_J=(-1)^{r+1}q\,P\Omega.
```

Suppose the module is nonzero and the even Clifford action is surjective onto its full endomorphism algebra. There is a unique $\eta\in\{\pm1\}$ such that $\Omega=\eta\,\mathrm{id}$. Set $\kappa=(-1)^{r+1}q\eta$. For every $\varepsilon\in\mathbb C$,

```math
\ker(\Omega_J-\kappa\varepsilon)=\ker(P-\varepsilon).
```

These spaces are residual Spin subrepresentations. For $\varepsilon^2=1$, the original axis projection $\pi_\varepsilon=(1+\varepsilon P)/2$ satisfies

```math
\pi_\varepsilon\Omega_J=\kappa\varepsilon\pi_\varepsilon.
```

There is an actual residual Spin element $g$ with $\Omega_J=i^{\ell_{2r}}c(g)$. On the original fibre $\ker(P-\varepsilon)$, the element $g$ acts by the scalar $i^{-\ell_{2r}}\kappa\varepsilon$. For the prescribed odd spin action and $r\ge1$, the $\pm1$ eigenspaces of $\Omega_J$ are irreducible residual Spin representations.

For every complex vector space $T$, define $c_T(v)=c(v)\otimes\mathrm{id}_T$ on $X\otimes T$. Then $\Omega_{J,T}=\kappa P_T$, and the original axis projection for $c_T$ has the same volume scalar $\kappa\varepsilon$. For a linear map $\phi:X\to Y$ between complex vector spaces and $x\in\mathbb C$, put

```math
\mathcal E_x(c,\phi)=(x+r)\phi c(e_{i_0})-
\sum_{j\in J}\phi\bigl(-\tfrac12c(e_{i_0})c(e_j)\bigr)c(e_j).
```

Then $\mathcal E_x(c,\phi)=x\phi c(e_{i_0})$ and

```math
\mathcal E_x(c_T,\phi\otimes\mathrm{id}_T)
=\mathcal E_x(c,\phi)\otimes\mathrm{id}_T.
```

**Proof.** The complementary-monomial formula gives

```math
c(e_{i_0})\Omega=-i^{\ell_{2r+1}}q\prod_{j\in J}c(e_j).
```

Since $\ell_{2r+1}-\ell_{2r}=2r+1$, multiplication by $-i$ gives $P\Omega=(-1)^{r+1}q\Omega_J$. The sign has square one, so the displayed volume identity follows. The square assertions follow from the Clifford square formula for an ordered orthonormal monomial.

The ambient volume commutes with the even Clifford algebra. Surjectivity of the even action therefore makes $\Omega$ central in the full endomorphism algebra. That center consists of scalar operators, so $\Omega=\eta\,\mathrm{id}$; nontriviality of the module and $\Omega^2=1$ give uniqueness and $\eta^2=1$. Thus $\Omega_J=\kappa P$, proving the eigenspace identity and the projection formula.

The ordered product over $J$ is the Clifford image of an element of the residual Spin group. Its action on the fibre is $i^{-\ell_{2r}}\kappa\varepsilon$. The eigenspace identity transfers irreducibility from the previously established axis constituents of the original odd spin action.

The tensor assertions follow by applying $A\mapsto A\otimes\mathrm{id}_T$ to the operator identities. Scalarity of the ambient volume is preserved under this operation; surjectivity onto all endomorphisms of $X\otimes T$ is unnecessary. Each summand in the end expression is $\tfrac12\phi c(e_{i_0})$, and $|J|=2r$, so $\mathcal E_x(c,\phi)=x\phi c(e_{i_0})$. Tensoring preserves this identity. $\square$

**Remark.** Precomposition of $c$ by the Clifford grade involution, defined by $v\mapsto-v$, preserves the Spin representation and $\Omega_J$, while it changes $P$ and $\eta$ to their negatives. Thus the volume label is unchanged when the corresponding axis label is reversed.

**Scope.** The original full Clifford extension is retained through its intrinsic sign $\eta$. The volume and Clifford end-expression identities retain arbitrary tensor multiplicities. Matching the volume labels with the manuscript's signed highest weights and norms, and identifying the end expression with the principal-series differential and fixed Weyl identities, remain open.
