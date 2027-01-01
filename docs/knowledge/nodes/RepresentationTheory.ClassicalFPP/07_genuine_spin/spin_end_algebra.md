---
id: classical_fpp.spin_end_algebra
title: The Clifford end-transition identity
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_clifford_maps
- classical_fpp.lorentz_root_space
- classical_fpp.spin_plane_action
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 46, Lemma 7.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinClifford
  - ClassicalFPP.SpinEndTransition
  declarations:
  - ClassicalFPP.SpinClifford.rotation_coordinate
  - ClassicalFPP.SpinClifford.rotation_commutator_right
  - ClassicalFPP.SpinClifford.rotation_commutator_left
  - ClassicalFPP.SpinClifford.halfRotation_coordinate
  - ClassicalFPP.SpinClifford.endTransition_eq
  - ClassicalFPP.SpinClifford.endTransition_ne_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Clifford end-transition identity

**Statement.** Put $n=\dim E>0$, $c_j=c(e_j)$, and $R_{ij}=-c_ic_j/2$. Fix an axis $e_0$ and a linear map $\phi:\Delta^{-\varepsilon}\to Y$. For every $x\in\mathbb C$,

```math
\left(x+\frac{n-1}{2}\right)\phi c_0-
\sum_{j\ne0}\phi R_{0j}c_j=x\phi c_0.
```

This is an equality of linear maps $\Delta^\varepsilon\to Y$. If $\phi\ne0$ and $x\ne0$, the resulting map is nonzero. For $i\ne j$, the commutators are $[R_{ij},c_j]=c_i$ and $[R_{ij},c_i]=-c_j$.

**Proof plan.**

1. Each summand satisfies $R_{0j}c_j=c_0/2$. Sum the $n-1$ terms. Multiplication by $e_0$ is bijective. $\square$

**Scope.** The inducing-fibre map is retained. The operators $R_{ij}$ are the derivatives of the same oriented spin subgroups whose defining derivatives are $L_{ij}$; the local orthogonal root half-sum is checked separately. Identification with the chosen global parabolic and its principal-series action remains necessary for [[node:classical_fpp.result_7_1|Lemma 7.1]].
