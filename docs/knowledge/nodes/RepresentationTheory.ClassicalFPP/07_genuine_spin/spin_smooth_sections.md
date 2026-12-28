---
id: classical_fpp.spin_smooth_sections
title: Smooth spin sections and residual multiplicity
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_cover_smooth
- classical_fpp.spin_compact_transition
- classical_fpp.spin_odd_action
- classical_fpp.spin_full_transition
- classical_fpp.spin_odd_branching
source:
  spans:
  - artifact: proof-classicalfpp-spinsmoothsections
    locator: line 116, ClassicalFPP.SpinClifford.smoothOddAxisCompactMultiplicity_finrank
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinSmoothSections
  declarations:
  - ClassicalFPP.SpinClifford.isSmoothFiniteRepresentation_clifford
  - ClassicalFPP.SpinClifford.isSmoothFiniteRepresentation_full
  - ClassicalFPP.SpinClifford.isSmoothFiniteRepresentation_odd
  - ClassicalFPP.SpinClifford.isSmoothFiniteRepresentation_half
  - ClassicalFPP.SpinClifford.endSectionMap_mem_smooth
  - ClassicalFPP.SpinClifford.smoothEndMultiplicity_finrank
  - ClassicalFPP.SpinClifford.fullEndSectionMap_mem_smooth
  - ClassicalFPP.SpinClifford.smoothAxisCompactMultiplicity_finrank
  - ClassicalFPP.SpinClifford.smoothOddAxisCompactMultiplicity_finrank
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Smooth spin sections and residual multiplicity

**Statement.** Let $E=\mathbb R^n$, $n>0$, and use Clifford multiplication $c(v)^2=-\langle v,v\rangle$. Give its real Clifford algebra the real module topology and $K=\operatorname{Spin}(E)$ the induced topology and covered special-orthogonal Lie-group structure. Every finite-dimensional complex even Clifford action is smooth in this structure, including the prescribed odd spin and half-spin actions.

Fix a unit coordinate vector $e_0$, put $M=\operatorname{Spin}(e_0^\perp)$, let $\mu$ be the action on a finite-dimensional full Clifford module $X$, and let $\sigma$ be a complex $M$-representation. For every $M$-intertwiner $\psi:X|_M\to\sigma$, the sections $T_x(v)(k)=x\psi(c(e_0)\mu(k^{-1})v)$ belong to the smooth locally finite part of $\operatorname{Coind}_M^K\sigma$, defined as the sum of its finite-dimensional smooth $K$-subrepresentations.

In even dimension, let $\mu_\varepsilon$ be the half-spin action on the normalized-volume eigenspace $\Delta^\varepsilon$, where $\varepsilon^2=1$. For every $M$-isomorphism $\phi:\Delta^{-\varepsilon}|_M\simeq\sigma$, the sections

$$T_x(v)(k)=x\phi\bigl(c(e_0)\mu_\varepsilon(k^{-1})v\bigr)$$

also belong to this smooth locally finite part. The multiplicity of $\Delta^\varepsilon$ in that part is one.

In odd dimension $2r+1\ge3$, let $\Delta$ carry the prescribed spin action and put $\Delta_\varepsilon=\ker(-i\,c(e_0)-\varepsilon)$. For each $\varepsilon\in\{1,-1\}$, the multiplicity of $\Delta$ in the smooth locally finite part of $\operatorname{Coind}_M^K\Delta_\varepsilon$ is one.

**Proof plan.**

1. Restrict the complex even Clifford action to real scalars and use the existing smoothness theorem. The resulting actions equal the given spin and half-spin actions. Factor intertwiners from finite-dimensional smooth representations through the smooth locally finite part; combine its multiplicity isomorphism with the corresponding residual multiplicity-one theorem. $\square$

**Scope.** The assertions retain the actual spin group, covered atlas, inducing representation, and fibre map. For full-spin sources the fibre map may be a projection from a reducible residual restriction. Half-spin multiplicity one retains its stated residual isomorphism. Identification with the parabolic differential action and normalized long intertwiner remains outstanding.
