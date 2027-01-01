---
id: classical_fpp.result_9_2
title: Proposition 9.2 in the real and quaternionic realizations of §9.3 (application to Theorem 1.1)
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
  - AlgebraicFPP.RealPrescribedProposition
  - AlgebraicFPP.RealTwoProposition
  - AlgebraicFPP.GeneralLinearProposition
  - AlgebraicFPP.VoganSphericalBlock
  - AlgebraicFPP.VoganRealLines
  - AlgebraicFPP.RealSelectedTransfer
  - AlgebraicFPP.QuaternionicSelectedTransfer
  - AlgebraicFPP.RealOriginalTheorem
  - AlgebraicFPP.QuaternionicOriginalTheorem
  declarations:
  - ClassicalFPP.ABPTV.proposition92_real_prescribed
  - ClassicalFPP.ABPTV.proposition92_real_two
  - ClassicalFPP.ABPTV.proposition92_quaternionic
  - ClassicalFPP.SectionNine.FullLevi.Block.transfer
  - ClassicalFPP.ABPTV.proposition92_real
  - ClassicalFPP.ABPTV.proposition92_real_lines
  - ClassicalFPP.SectionNine.TypeBD.Matrices.proposition92_real_of_inducing_spectrum
  - ClassicalFPP.SectionNine.TypeC.Matrices.proposition92_quaternionic_of_inducing_spectrum
  - ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_real
  - ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_quaternionic
---

# 9.2 — Transfer to real and quaternionic general linear groups

**Statement in the manuscript.** Let $`\mathbb F=\mathbb R`$ or $`\mathbb H`$. Suppose $`X`$ is an irreducible Hermitian $`\mathrm{GL}(n,\mathbb F)`$-module of real infinitesimal character $`\Lambda`$ with no proper weakly good realization. Fix a lowest type $`V_\mu`$ and normalize positively there. If consecutive entries of the decreasing arrangement of $`\Lambda`$ differ by more than one, some $`V_\tau\subset V_\mu\otimes W_{\mathbb F}(n)`$ satisfies $`q_X(\tau)>0`$.

**Proof.** Separate the complex general linear factors and the residual factors. If all their spectral gaps satisfy the bounds of [Lemma 9.1](../../../paper/09.md#L11), the ambient gap gives a proper good-range realization. Otherwise apply [Vogan, Proposition 10.2(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=27) for the full Levi, and tensor with positive lowest lines on the complementary factors. See the [proof of the comparison](../../../paper/Justification.md#the-comparison-with-one-factor). For $`\mathbb H`$ use the extremal compact change and for $`\mathbb R`$ use the horizontal two-strip rule, including the column-length boundary. The factor and occurrence calculations are on pp. 64–66. $`\square`$

## Application in Lean

The real argument retains the prescribed lowest type under a determinant twist. The quaternionic argument extends trivially across the positive scalars. An arbitrary common real translation of the spectrum is allowed.

Write $`Y`$ for the full Levi correspondent and $`J_k`$ for the chosen spherical factor. With the lowest-type normalizations and neighboring types of [entry 12](../../../paper/admissions.md#12-the-full-levi-correspondence), the negative indices of the multiplicity forms satisfy
```math
q_{\sigma_k}(X)\ge q_{\omega_k}(Y)\ge q_{\tau_k}(J_k).
```

The first inequality is the comparison for the full Levi. The second follows by tensoring with positive lowest-type lines on the other factors.

**Assumptions.** [2](../../../paper/admissions.md#2-the-good-range) · [3(b)](../../../paper/admissions.md#3-the-complex-classical-case-and-its-spherical-specialization) · [12(a)](../../../paper/admissions.md#12-the-full-levi-correspondence) · [12(b)](../../../paper/admissions.md#12-the-full-levi-correspondence) · [12(c)](../../../paper/admissions.md#12-the-full-levi-correspondence)

[The full Levi comparison](../../../paper/Justification.md#the-comparison-with-one-factor) · [Determinant twist](../../../paper/Justification.md#the-prescribed-orthogonal-type) · [Dimension two](../../../paper/Justification.md#the-real-group-in-dimension-two)

**Lean.** [`proposition92_real_prescribed`](../../../../../lean/AlgebraicFPP/RealPrescribedProposition.lean#L31) · [`proposition92_real_two`](../../../../../lean/AlgebraicFPP/RealTwoProposition.lean#L55) · [`proposition92_quaternionic`](../../../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L113) · [`transfer`](../../../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L71) · [`proposition92_real`](../../../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L34) · [`proposition92_real_lines`](../../../../../lean/AlgebraicFPP/VoganRealLines.lean#L38) · [`proposition92_real_of_inducing_spectrum`](../../../../../lean/AlgebraicFPP/RealSelectedTransfer.lean#L41) · [`proposition92_quaternionic_of_inducing_spectrum`](../../../../../lean/AlgebraicFPP/QuaternionicSelectedTransfer.lean#L39) · [`theorem11_real`](../../../../../lean/AlgebraicFPP/RealOriginalTheorem.lean#L41) · [`theorem11_quaternionic`](../../../../../lean/AlgebraicFPP/QuaternionicOriginalTheorem.lean#L48)
