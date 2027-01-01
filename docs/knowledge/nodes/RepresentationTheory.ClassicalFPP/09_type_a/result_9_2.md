---
id: classical_fpp.result_9_2
title: Proposition 9.2 in the real and quaternionic realizations of §9.3
kind: proposition
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_9_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 64, Proposition 9.2
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.GeneralLinearProposition
  - AlgebraicFPP.VoganSphericalBlock
  declarations:
  - ClassicalFPP.ABPTV.proposition92_real
  - ClassicalFPP.ABPTV.proposition92_quaternionic
  - ClassicalFPP.SectionNine.FullLevi.Block.transfer
---

# 9.2 — Transfer to real and quaternionic general linear groups

**Statement in the manuscript.** Let $\mathbb F=\mathbb R$ or $\mathbb H$. Suppose $X$ is an irreducible Hermitian $\mathrm{GL}(n,\mathbb F)$-module of real infinitesimal character $\Lambda$ with no proper weakly good realization. Fix a lowest type $V_\mu$ and normalize positively there. If consecutive entries of the decreasing arrangement of $\Lambda$ differ by more than one, some $V_\tau\subset V_\mu\otimes W_{\mathbb F}(n)$ satisfies $q_X(\tau)>0$.

**Proof.** Separate the complex general linear factors and the residual factors. If all their spectral gaps satisfy the bounds of [Lemma 9.1](../../../paper/09.md#L11), the ambient gap gives a proper good-range realization. Otherwise apply Vogan, Proposition 10.2(b), for the full Levi, and tensor with positive lowest lines on the complementary factors. See the [proof of the comparison](../../../paper/Justification.md#the-comparison-with-one-factor). For $\mathbb H$ use the extremal compact change and for $\mathbb R$ use the horizontal two-strip rule, including the column-length boundary. The factor and occurrence calculations are on pp. 64–66. $\square$

## Lean verification

The proof gives a negative vector in a neighbor of the prescribed lowest type. In real dimension two it uses the full orthogonal group. In higher real dimensions it uses the reflection extension or the two conjugate summands. The determinant twist allows every admissible partition while retaining the given lowest type and form. The quaternionic proof uses the trivial extension to positive scalars. All three allow a common real translate of (25). See [the determinant argument](../../../paper/Justification.md#the-prescribed-orthogonal-type). See [the degree-two argument](../../../paper/Justification.md#the-real-group-in-dimension-two).

[`proposition92_real`](../../../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L34) · [`proposition92_quaternionic`](../../../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L113) · [`transfer`](../../../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L71) · [`proposition92_real_two`](../../../../../lean/AlgebraicFPP/RealTwoProposition.lean#L55) · [`proposition92_real_lines`](../../../../../lean/AlgebraicFPP/VoganRealLines.lean#L38) · [`proposition92_real_prescribed`](../../../../../lean/AlgebraicFPP/RealPrescribedProposition.lean#L31) · [Dependencies](../../../paper/dependence.md)
