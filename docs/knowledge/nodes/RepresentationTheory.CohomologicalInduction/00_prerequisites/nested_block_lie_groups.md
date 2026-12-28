---
id: classical_fpp.nested_block_lie_groups
title: Original nested parabolics and their full compact intersections
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.nested_block_characters
- classical_fpp.type_a_common_haar
source:
  spans:
  - artifact: proof-classicalfpp-nestedblockcompactatlas
    locator: line 121, ClassicalFPP.MatrixNormalization.normalizedNestedCharacter_comp_compact_eq_one
lean:
  repository: fpp
  modules:
  - ClassicalFPP.NestedBlockFlag
  - ClassicalFPP.NestedBlockLieGroup
  - ClassicalFPP.NestedBlockCompact
  - ClassicalFPP.NestedBlockCompactAtlas
  declarations:
  - ClassicalFPP.MatrixNormalization.leviBlocks_fst_apply
  - ClassicalFPP.MatrixNormalization.leviBlocks_snd_apply
  - ClassicalFPP.MatrixNormalization.nestedBlockWeights
  - ClassicalFPP.MatrixNormalization.blockTriangular_nestedBlockWeights_iff
  - ClassicalFPP.MatrixNormalization.nestedBlockFlag_le_outer
  - ClassicalFPP.MatrixNormalization.mem_nestedBlockParabolic_iff_flag
  - ClassicalFPP.MatrixNormalization.nestedBlockFlagEquiv
  - ClassicalFPP.MatrixNormalization.nestedBlockFlagEquiv_coe
  - ClassicalFPP.MatrixNormalization.nestedBlockChartedSpace
  - ClassicalFPP.MatrixNormalization.lieGroup_nestedBlock
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlockFlagEquiv
  - ClassicalFPP.MatrixNormalization.contMDiff_into_nestedBlock_iff
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlock_inclusion
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlockProjection
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlockSection
  - ClassicalFPP.MatrixNormalization.exists_nestedBlockLieAlgebraEquiv
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlockLog
  - ClassicalFPP.MatrixNormalization.contMDiff_normalizedNestedCharacter
  - ClassicalFPP.MatrixNormalization.normalizedNestedCharacter_stages_differential
  - ClassicalFPP.MatrixNormalization.leviBlocks_section_of_orthogonal
  - ClassicalFPP.MatrixNormalization.leviBlocks_mem_orthogonal
  - ClassicalFPP.MatrixNormalization.nestedBlockCompact
  - ClassicalFPP.MatrixNormalization.nestedBlockCompactInclusion
  - ClassicalFPP.MatrixNormalization.nestedBlockCompactInclusion_coe
  - ClassicalFPP.MatrixNormalization.nestedBlockCompactEquiv
  - ClassicalFPP.MatrixNormalization.nestedBlockCompactEquiv_coe
  - ClassicalFPP.MatrixNormalization.nestedBlockCompactEquiv_projection
  - ClassicalFPP.MatrixNormalization.compactSpace_nestedBlockCompact
  - ClassicalFPP.MatrixNormalization.nestedBlockCompactChartedSpace
  - ClassicalFPP.MatrixNormalization.lieGroup_nestedBlockCompact
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlockCompactEquiv
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedBlockCompactMaps
  - ClassicalFPP.MatrixNormalization.nestedBlockLog_comp_compact_eq_one
  - ClassicalFPP.MatrixNormalization.normalizedNestedCharacter_comp_compact_eq_one
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Original nested parabolics and their full compact intersections

**Theorem.** Let $J,A,D,B,C$ be finite ordered sets, with identifications $J\simeq A\sqcup D$ and $D\simeq B\sqcup C$. Let $P\subset\mathrm{GL}(\mathbb R^J)$ preserve $\mathbb R^A$, and let $P'\subset\mathrm{GL}(\mathbb R^D)$ preserve $\mathbb R^B$. Write the original outer Levi projection as $g\mapsto(a_g,d_g)$, and define
$$
R=\{g\in P:d_g\in P'\},\qquad q(g)=(a_g,d_g).
$$
The identity on ambient matrices is an isomorphism of topological groups from $R$ onto the parabolic preserving the flag
$$
0\subset\mathbb R^A\subset\mathbb R^A\oplus\mathbb R^B\subset\mathbb R^J.
$$
Equip the flag parabolic with the atlas of the unit group of its finite-dimensional real algebra of block upper triangular matrices, and transport this atlas to $R$. For every smooth real manifold $X$, a map $X\to R$ is smooth if and only if its underlying matrix-valued map is smooth. The original inclusion $R\to P$, projection $q:R\to\mathrm{GL}(\mathbb R^A)\times P'$, and section $(a,h)\mapsto\operatorname{diag}(a,h)$ are smooth.

Let $\mathfrak r$ be the real Lie algebra of matrices upper triangular in the three indicated blocks. There is a Lie algebra isomorphism $E:\operatorname{Lie}(R)\to\mathfrak r$ such that $E(X)$, regarded as an ambient matrix, is the differential of the original ambient inclusion applied to $X$.

Put $K_R=R\cap O(\mathbb R^J)$, with the original matrix inclusions understood. The map
$$
O(\mathbb R^A)\times\bigl(P'\cap O(\mathbb R^D)\bigr)
 \longrightarrow K_R,\qquad (a,h)\longmapsto\operatorname{diag}(a,h)
$$
is an isomorphism of topological groups. Its inverse is the original block projection. In particular, $K_R$ is compact and isomorphic to the product of the three full orthogonal groups. Transport the product of their canonical Lie group structures to $K_R$. The displayed isomorphism and both inclusions $K_R\to R$, $K_R\to O(\mathbb R^J)$ are smooth.

Write $b_g,c_g$ for the two diagonal blocks of $d_g$, and put $\ell_R(g)=(\log|\det a_g|,\log|\det b_g|,\log|\det c_g|)$. For $H\in\{R,P,P'\}$, define $\Delta_H$ by $(R_h)_*m_H=\Delta_H(h)m_H$, where $m_H$ is a left Haar measure and $R_h(x)=xh$, and put $\kappa_H=\Delta_H^{1/2}>0$. For every real-linear $\zeta:\mathbb R^3\to\mathbb C$, both $\ell_R$ and $\kappa_Re^{\zeta\circ\ell_R}$ are smooth, and
$$
\ell_R|_{K_R}=0,\qquad
\left.\kappa_Re^{\zeta\circ\ell_R}\right|_{K_R}=1.
$$
Empty blocks and all components of the full orthogonal groups are included.

Let $\ell_P$ and $\ell_{P'}$ be the logarithmic absolute determinants of the two original diagonal blocks in $P$ and $P'$, respectively. For arbitrary real-linear $\nu,\mu:\mathbb R^2\to\mathbb C$, put $\zeta(x,y,z)=\nu(x,y+z)+\mu(y,z)$ and define $\chi_R=\kappa_Re^{\zeta\circ\ell_R}$, $\chi_P=\kappa_Pe^{\nu\circ\ell_P}$ and $\chi_{P'}=\kappa_{P'}e^{\mu\circ\ell_{P'}}$. Identify $\operatorname{Lie}(\mathbb C^\times)$ with $\mathbb C$ in these character differentials. Write $i:R\to P$ for inclusion and $q_D:R\to P'$ for the second component of $q$. Then, for every $X\in\operatorname{Lie}(R)$,
$$
d\chi_R(X)=d\chi_P(di(X))+d\chi_{P'}(dq_D(X)).
$$

**Proof.** On each diagonal block, the original Levi retraction retains every matrix entry. Thus the second Levi block is the original $D\times D$ submatrix. The three-block flag condition is precisely the outer flag condition together with the inner flag condition on that submatrix. The identity on ambient matrices therefore gives the asserted topological isomorphism.

Transport the existing matrix-parabolic Lie group atlas along this isomorphism. The matrix smoothness criterion follows from the corresponding criterion for the original flag parabolic. The projection, section and inclusion are continuous homomorphisms between finite-dimensional real Lie groups and hence are smooth. The Lie algebra isomorphism is the differential of the flag identification followed by the original matrix-parabolic Lie algebra isomorphism. The chain rule identifies its ambient matrix with the differential of the original ambient inclusion.

An orthogonal element of $P$ belongs to the original outer Levi subgroup. Its two diagonal blocks are orthogonal, and its block-diagonal reconstruction equals the original matrix. Restricting the block projection and section therefore gives the displayed compact isomorphism. The original two-block compact theorem identifies $P'\cap O(\mathbb R^D)$ with $O(\mathbb R^B)\times O(\mathbb R^C)$, including empty factors. Compactness follows. Transporting the product atlas gives the asserted Lie group structure, and continuity of the original homomorphisms gives their smoothness.

Smoothness of $\ell_R$ follows by composing the smooth block projection with the original determinant logarithms. The [preceding half-modular formula](nested_block_characters.md) expresses $\kappa_R$ as the exponential of a real-linear functional of $\ell_R$, proving smoothness of every normalized character. On $K_R$, each original diagonal block is orthogonal, so every determinant has absolute value one. Thus $\ell_R=0$, and the same formula proves normalized compact triviality. Finally, differentiate the previously proved identity $\chi_R=(\chi_P\circ i)(\chi_{P'}\circ q_D)$. The product and chain rules, together with the value one at the identity, give the displayed scalar differential formula. $\square$

**Scope.** The actual nested parabolic and its compact intersection now have the required smooth identifications and original inclusions. Comparison of the ambient induced Lie algebra actions in stages, finite generation, rational compact comparison, classified standard modules and the long intertwiner remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
