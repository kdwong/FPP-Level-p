---
id: classical_fpp.nested_block_characters
title: Normalized characters for nested real general linear parabolics
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.type_a_block_normalization
source:
  spans:
  - artifact: proof-classicalfpp-nestedblockcharacters
    locator: line 134, ClassicalFPP.MatrixNormalization.normalizedCharacter_nestedBlock
lean:
  repository: fpp
  modules:
  - ClassicalFPP.NestedBlockParabolic
  - ClassicalFPP.ProductModularCharacter
  - ClassicalFPP.NestedBlockModular
  - ClassicalFPP.TypeABlockDeterminant
  - ClassicalFPP.NestedBlockCharacters
  declarations:
  - ClassicalFPP.MatrixNormalization.nestedBlockParabolic
  - ClassicalFPP.MatrixNormalization.nestedBlockProjection
  - ClassicalFPP.MatrixNormalization.continuous_nestedBlockProjection
  - ClassicalFPP.MatrixNormalization.nestedBlockSection
  - ClassicalFPP.MatrixNormalization.nestedBlockProjection_section
  - ClassicalFPP.MatrixNormalization.nestedBlockRadical
  - ClassicalFPP.MatrixNormalization.nestedBlockProjection_radical
  - ClassicalFPP.MatrixNormalization.nestedBlockSplitHomeomorph
  - ClassicalFPP.MatrixNormalization.nestedBlockSplitHomeomorph_apply
  - ClassicalFPP.MatrixNormalization.locallyCompactSpace_nestedBlockParabolic
  - ClassicalFPP.MatrixNormalization.secondCountableTopology_nestedBlockParabolic
  - ClassicalFPP.NormalizedParabolic.modularCharacter_prod
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_prod
  - ClassicalFPP.MatrixNormalization.modularCharacter_nestedBlockRadical
  - ClassicalFPP.MatrixNormalization.modularCharacter_nestedBlockSection
  - ClassicalFPP.MatrixNormalization.modularCharacter_nestedBlockParabolic
  - ClassicalFPP.MatrixNormalization.halfModularCharacter_nestedBlockParabolic
  - ClassicalFPP.MatrixNormalization.det_typeABlockRadical
  - ClassicalFPP.MatrixNormalization.det_typeABlockLevi
  - ClassicalFPP.MatrixNormalization.det_eq_mul_leviBlocks
  - ClassicalFPP.MatrixNormalization.logAbsDet_eq_sum_blockLog
  - ClassicalFPP.MatrixNormalization.mergeBlockCoordinates
  - ClassicalFPP.MatrixNormalization.stagedBlockParameter
  - ClassicalFPP.MatrixNormalization.stagedBlockParameter_surjective
  - ClassicalFPP.MatrixNormalization.nestedBlockLog
  - ClassicalFPP.MatrixNormalization.continuous_nestedBlockLog
  - ClassicalFPP.MatrixNormalization.nestedBlockLog_coarse
  - ClassicalFPP.MatrixNormalization.parameterCharacter_nestedBlock
  - ClassicalFPP.MatrixNormalization.nestedHalfRootFunctional
  - ClassicalFPP.MatrixNormalization.nestedHalfRootFunctional_apply
  - ClassicalFPP.MatrixNormalization.halfModularCharacter_eq_nestedParameterCharacter
  - ClassicalFPP.MatrixNormalization.normalizedCharacter_eq_nestedParameterCharacter
  - ClassicalFPP.MatrixNormalization.normalizedCharacter_nestedBlock
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized characters for nested real general linear parabolics

**Theorem.** Let $A,B,C,D,J$ be finite ordered sets, and fix identifications $J\simeq A\sqcup D$ and $D\simeq B\sqcup C$. Put $a=|A|$, $b=|B|$, $c=|C|$. Let $P\subset\mathrm{GL}(\mathbb R^J)$ preserve $\mathbb R^A$, and let $P'\subset\mathrm{GL}(\mathbb R^D)$ preserve $\mathbb R^B$. Write the original Levi projection of $P$ as $g\mapsto(a_g,d_g)$, and put
```math
R=\{g\in P:d_g\in P'\},\qquad q(g)=(a_g,d_g)\in\mathrm{GL}(\mathbb R^A)\times P'.
```
These are the actual subgroups and block projections. The multiplication map
```math
\mathrm{Mat}_{A\times D}(\mathbb R)\times
  (\mathrm{GL}(\mathbb R^A)\times P')\longrightarrow R,
\qquad (X,(u,h))\longmapsto
 \begin{pmatrix}1&X\\0&1\end{pmatrix}\begin{pmatrix}u&0\\0&h\end{pmatrix}
```
is a homeomorphism. In particular, $R$ is locally compact and second countable.

For each group $H$ occurring below, define its modular character by $(R_h)_*m_H=\Delta_H(h)m_H$, where $m_H$ is a left Haar measure and $R_h(x)=xh$, and put $\kappa_H=\Delta_H^{1/2}>0$. Then
```math
\Delta_R(g)=\Delta_P(g)\Delta_{P'}(d_g),\qquad
\kappa_R(g)=\kappa_P(g)\kappa_{P'}(d_g).
```
If the diagonal blocks of $d_g$ are $b_g,c_g$, define
```math
\ell_R(g)=(x,y,z)=(\log|\det a_g|,\log|\det b_g|,\log|\det c_g|).
```
This is a continuous additive homomorphism, and the original outer logarithm satisfies $\ell_P(g)=(x,y+z)$. For arbitrary real-linear maps $\nu,\mu:\mathbb R^2\to\mathbb C$, put
```math
\zeta_{\nu,\mu}(x,y,z)=\nu(x,y+z)+\mu(y,z).
```
Every real-linear functional on $\mathbb R^3$ has this form. The normalized characters satisfy
```math
\kappa_R(g)e^{\zeta_{\nu,\mu}(\ell_R(g))}
=\bigl(\kappa_P(g)e^{\nu(\ell_P(g))}\bigr)
 \bigl(\kappa_{P'}(d_g)e^{\mu(\ell_{P'}(d_g))}\bigr).
```
Moreover,
```math
\kappa_R=e^{\rho_R\circ\ell_R},\qquad
\rho_R(x,y,z)=\frac{(b+c)x+(c-a)y-(a+b)z}{2},
```
so multiplication by $\kappa_R$ shifts every fine parameter $\zeta$ to $\zeta+\rho_R$. Empty blocks and negative block determinants are permitted.

**Proof.** Restrict the original two-block split multiplication homeomorphism to the inverse image of $P'$ under the second block projection. Its inverse has second coordinate $q(g)$, so it restricts to the displayed homeomorphism.

The modular character of a product of locally compact second countable groups is the product of their modular characters: use the product of left Haar measures and push each factor forward by right translation. General linear groups are unimodular. In both split extensions, $(u,h)$ acts on the outer rectangular radical by the same linear automorphism $X\mapsto uXh^{-1}$. If its pushforward multiplies additive Haar measure by $t$, the split-extension modular formula gives $\Delta_P(\mathrm{diag}(u,h))=t^{-1}$ and $\Delta_R(\mathrm{diag}(u,h))=t^{-1}\Delta_{P'}(h)$. Conjugation by $\mathrm{diag}(-1,1)$ takes each element of the outer radical to its inverse. Its positive modular character is therefore one, in both groups. The split decomposition proves the modular identity for every $g$; taking positive square roots proves the half-modular identity.

The determinant of an upper block triangular matrix is the product of its diagonal-block determinants. Taking logarithmic absolute values gives $\ell_P=(x,y+z)$, and the exponential addition formula proves the normalized-character identity. For an arbitrary $\zeta$, choose $\nu(s,t)=\zeta(s,0,0)$ and $\mu(y,z)=\zeta(0,y,z)$. Finally, the two original half-root functionals add to
```math
\frac{(b+c)x-a(y+z)}2+\frac{cy-bz}2=\rho_R(x,y,z).
```
The original two-block half-modular formulas therefore give the asserted shift. $\square$

**Scope.** This theorem compares the actual normalizing characters for nested real general linear parabolics, with arbitrary outer and inner parameters. The ambient Lie algebra actions under induction in stages, finite generation, rational compact comparisons, classified standard modules and the long intertwiner remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
