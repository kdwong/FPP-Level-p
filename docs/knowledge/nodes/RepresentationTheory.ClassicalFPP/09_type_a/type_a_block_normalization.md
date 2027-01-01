---
id: classical_fpp.type_a_block_normalization
title: Actual two-block half-modular character and differential
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.parameter_affine
source:
  spans:
  - artifact: proof-classicalfpp-typeablockdifferential
    locator: line 59, ClassicalFPP.MatrixNormalization.normalizedBlockCharacter_differential
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RealMatrixLogDet
  - ClassicalFPP.TypeABlockNormalization
  - ClassicalFPP.TypeABlockDifferential
  declarations:
  - ClassicalFPP.MatrixNormalization.contDiff_det
  - ClassicalFPP.MatrixNormalization.hasFDerivAt_det_one
  - ClassicalFPP.MatrixNormalization.logAbsDet
  - ClassicalFPP.MatrixNormalization.logAbsDet_apply
  - ClassicalFPP.MatrixNormalization.contMDiff_logAbsDet
  - ClassicalFPP.MatrixNormalization.hasFDerivAt_log_det_one
  - ClassicalFPP.MatrixNormalization.logAbsDet_eq_zero_of_orthogonal
  - ClassicalFPP.MatrixNormalization.logAbsDet_differential
  - ClassicalFPP.MatrixNormalization.leviBlocks
  - ClassicalFPP.MatrixNormalization.contMDiff_leviBlocks
  - ClassicalFPP.MatrixNormalization.blockLog
  - ClassicalFPP.MatrixNormalization.blockLog_apply
  - ClassicalFPP.MatrixNormalization.contMDiff_blockLog
  - ClassicalFPP.MatrixNormalization.halfRootFunctional
  - ClassicalFPP.MatrixNormalization.halfRootFunctional_apply
  - ClassicalFPP.MatrixNormalization.halfModularCharacter_eq_parameterCharacter
  - ClassicalFPP.MatrixNormalization.normalizedCharacter_eq_parameterCharacter
  - ClassicalFPP.MatrixNormalization.blockLog_comp_compact_eq_one
  - ClassicalFPP.MatrixNormalization.normalizedCharacter_comp_compact_eq_one
  - ClassicalFPP.MatrixNormalization.blockTraceDifferential
  - ClassicalFPP.MatrixNormalization.blockLog_differential
  - ClassicalFPP.MatrixNormalization.contMDiff_normalizedBlockCharacter
  - ClassicalFPP.MatrixNormalization.normalizedBlockCharacter_differential
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Actual two-block half-modular character and differential

**Theorem.** Let $A,D$ be finite ordered sets, with $p=|A|$ and $q=|D|$. Let $P$ be the subgroup of $\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$ preserving $\mathbb R^A$, and write its original Levi retraction as
```math
g=\begin{pmatrix}a&b\\0&d\end{pmatrix}\longmapsto(a,d).
```
Let $K$ be the full orthogonal subgroup. Define the additive homomorphism $\ell:P\to\mathbb R^2$ and the real-linear functional $\rho:\mathbb R^2\to\mathbb C$ by
```math
\ell(g)=(\log|\det a|,\log|\det d|),
\qquad \rho(x,y)=\frac{qx-py}{2}.
```
For every real-linear $\nu:\mathbb R^2\to\mathbb C$, put $\chi_\nu(g)=\exp(\nu(\ell(g)))$. For a left Haar measure $\mu$ on $P$, define $\Delta_P$ by $(R_g)_*\mu=\Delta_P(g)\mu$, where $R_g(h)=hg$. Let $\kappa=\Delta_P^{1/2}$ be the positive half-modular character. Then $\ell$ and $\kappa\chi_\nu$ are smooth,
```math
\kappa=\chi_\rho,\qquad
\kappa\chi_\nu=\chi_{\nu+\rho},\qquad
\ell|_{P\cap K}=0,\qquad (\kappa\chi_\nu)|_{P\cap K}=1.
```
For $X\in\mathrm{Lie}(P)$, let $A_X,D_X$ be the matrices obtained by differentiating the two original Levi block projections. Then
```math
d\ell(X)=(\mathrm{tr}\,A_X,\mathrm{tr}\,D_X),\qquad
d(\kappa\chi_\nu)(X)
=(\nu+\rho)(\mathrm{tr}\,A_X,\mathrm{tr}\,D_X).
```
Empty blocks and negative block determinants are permitted.

**Proof.** The existing modular-character theorem for the original matrix parabolic gives
```math
\kappa(g)=\exp\!\left(\frac{q\log|\det a|-p\log|\det d|}{2}\right).
```
The exponential addition formula proves the two character identities. The actual Levi retraction and its identification with the product of the two general linear groups are smooth. The determinant is smooth, and its differential at the identity is the trace, as follows by differentiating its alternating multilinear expression in the rows. The chain rule therefore gives smoothness of $\ell$ and the displayed formula for $d\ell$. Differentiating the exponential at $\ell(1)=0$ proves the scalar character formula.

The original intersection identity $P\cap K=L\cap K$ places every compact element in the Levi subgroup. Both original blocks are orthogonal, so their determinants have absolute value one. Thus $\ell$ vanishes on the entire compact intersection, and the character identity proves compact triviality. $\square$

**Scope.** The formulas concern the actual real general linear parabolic and its actual Levi retraction. The parabolic adjoint trace is identified in the [separate theorem](type_a_adjoint_trace.md). Analogous concrete normalizations for other real classical groups, the fixed Weyl comparison, Hermitian normalization and regular specialization remain outstanding. The two authorized external assumptions are unchanged.
