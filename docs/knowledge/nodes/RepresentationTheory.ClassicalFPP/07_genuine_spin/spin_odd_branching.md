---
id: classical_fpp.spin_odd_branching
title: Odd spin restriction and its two inducing fibres
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_odd_action
- classical_fpp.spin_residual
- classical_fpp.compact_section_evaluation
source:
  spans:
  - artifact: proof-classicalfpp-spinaxismultiplicity
    locator: line 85, ClassicalFPP.SpinClifford.odd_axisEndSectionMap_ne_zero
lean:
  repository: fpp
  modules:
  - ClassicalFPP.InvolutionProjection
  - ClassicalFPP.CliffordAxisBasis
  - ClassicalFPP.SpinAxis
  - ClassicalFPP.SpinAxisSpan
  - ClassicalFPP.SpinAxisMultiplicity
  declarations:
  - ClassicalFPP.involutionProjection_val
  - ClassicalFPP.SpinClifford.evenBasis_coordinate_anticommute
  - ClassicalFPP.SpinClifford.axisSubrepresentation_isCompl
  - ClassicalFPP.SpinClifford.axisProjectionIntertwiner_surjective
  - ClassicalFPP.SpinClifford.axisProjectionIntertwiner_coordinate
  - ClassicalFPP.SpinClifford.axisSubrepresentation_nontrivial
  - ClassicalFPP.SpinClifford.mem_residual_span_of_axis_commute
  - ClassicalFPP.SpinClifford.axisSubrepresentation_hom_eq_zero_of_ne
  - ClassicalFPP.SpinClifford.axisProjectionIntertwiner_ne_zero
  - ClassicalFPP.SpinClifford.odd_residual_irreducible
  - ClassicalFPP.SpinClifford.odd_residual_cross_eq_zero
  - ClassicalFPP.SpinClifford.odd_residual_end_finrank
  - ClassicalFPP.SpinClifford.axisMultiplicityEquiv
  - ClassicalFPP.SpinClifford.odd_axisCompactMultiplicity_finrank
  - ClassicalFPP.SpinClifford.odd_axisEndSectionMap_ne_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Odd spin restriction and its two inducing fibres

**Statement.** Let $r\ge1$, let $E=\mathbb R^{2r+1}$ with a distinguished unit coordinate vector $e_0$, put $K=\operatorname{Spin}(E)$ and $M=\operatorname{Spin}(e_0^\perp)$, and let $\mu$ be the prescribed odd spin action on $\Delta=\bigwedge\mathbb C^r$. Use its proved Clifford extension, with $c(v)^2=-\langle v,v\rangle$. Put $P=-i\,c(e_0)$, and for $\varepsilon\in\{1,-1\}$ define

$$\Delta_\varepsilon=\ker(P-\varepsilon),\qquad
\phi_\varepsilon=\frac{1+\varepsilon P}{2}:\Delta\longrightarrow\Delta_\varepsilon.$$

Then $\Delta|_M=\Delta_1\oplus\Delta_{-1}$. Both summands are nonzero, irreducible and inequivalent. Each has a one-dimensional endomorphism space. The maps $\phi_\varepsilon$ are surjective $M$-intertwiners, and

$$\phi_\varepsilon c(e_0)=i\varepsilon\phi_\varepsilon.$$

Restriction to $\Delta_\varepsilon$ identifies $\operatorname{Hom}_M(\Delta,\Delta_\varepsilon)$ with $\operatorname{End}_M(\Delta_\varepsilon)$. Consequently

$$\dim\operatorname{Hom}_K\!\left(\Delta,\operatorname{Coind}_M^K\Delta_\varepsilon\right)=1.$$

The full end section associated with $\phi_\varepsilon$ is nonzero for every nonzero parameter.

**Proof plan.**

1. Reuse the eigenspace projectors of an involution. The residual group fixes $e_0$, so it preserves both eigenspaces. Another invertible coordinate multiplication exchanges them and proves that both are nonzero.
2. The even Clifford algebra acts as the full endomorphism algebra. Averaging $T\mapsto(T+PTP)/2$ removes even coordinate words containing $e_0$; words avoiding $e_0$ are actual residual Spin elements. Compression therefore spans the endomorphisms of each summand, proving irreducibility. The involution $P$ belongs to the residual span, so distinct axis eigenvalues admit no intertwiner. Apply Schur's lemma.
3. Restriction and composition with $\phi_\varepsilon$ are inverse on the multiplicity spaces, since every cross-intertwiner vanishes. Apply Frobenius reciprocity and the nonvanishing theorem for the full end section. $\square$

**Scope.** The signs $\varepsilon$ are the eigenvalues of $-i\,c(e_0)$, with the actual fibre projections retained. The [[node:classical_fpp.spin_residual_volume_labels|residual-volume comparison]] identifies these eigenvalues with the normalized Clifford volume, with the exact orientation sign, and preserves the original projections under arbitrary tensor multiplicities. The signed highest-weight identification, norm calculations, and principal-series differential and Weyl comparisons remain separate.
