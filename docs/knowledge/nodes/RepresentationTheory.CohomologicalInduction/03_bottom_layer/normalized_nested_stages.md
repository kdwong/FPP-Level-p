---
id: classical_fpp.normalized_nested_stages
title: Normalized real general linear induction in stages
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.iterated_compact_action
- classical_fpp.inducing_evaluation
- classical_fpp.nested_compact_stages
source:
  spans:
  - artifact: proof-classicalfpp-normalizednestedcompactstages
    locator: line 179, ClassicalFPP.MatrixNormalization.exists_normalizedNestedCompactLieStages
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactInducedLieAction
  - ClassicalFPP.NormalizedNestedCompactStages
  declarations:
  - ClassicalFPP.CompactSections.IsCompactInducedLieAction
  - ClassicalFPP.CompactSections.compactInducedLieAction_unique
  - ClassicalFPP.MatrixNormalization.normalizedNestedCompactEquiv
  - ClassicalFPP.MatrixNormalization.normalizedNestedCompactEquiv_apply
  - ClassicalFPP.MatrixNormalization.normalizedNestedCompactLieAction_unique
  - ClassicalFPP.MatrixNormalization.normalizedNestedCompactLieAction_iff_flag
  - ClassicalFPP.MatrixNormalization.exists_normalizedNestedCompactLieStages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized real general linear induction in stages

**Definition.** Let $J=A\sqcup D$ and $D=B\sqcup C$ be decompositions of finite ordered sets. Let $P$ be the parabolic of $G=\mathrm{GL}(\mathbb R^J)$ preserving $\mathbb R^A$, and let $P_f$ be the parabolic preserving the flag $\mathbb R^A\subseteq\mathbb R^A\oplus\mathbb R^B$. Write $L$ and $L_f$ for the corresponding diagonal Levi subgroups. Put
```math
K=\mathrm O(\mathbb R^J),\qquad M=L\cap K,\qquad Q=P_f\cap L,\qquad C_0=Q\cap M,\qquad C_f=P_f\cap K.
```
The original inclusions identify $C_0$ with $C_f$. For $H\subseteq H'$, write $I_H^{H'}(\rho)$ for the smooth locally finite part of the right translation representation on functions $f$ satisfying $f(hx)=\rho(h)f(x)$. Smooth local finiteness means that every vector belongs to a finite-dimensional invariant subspace with smooth matrix coefficients. For a real Lie group $H$, write $\mathfrak h_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\,\mathrm{Lie}(H)$.

**Theorem.** Let $(V,\rho,\sigma)$ be a Harish–Chandra module for $(\mathfrak l_{f,\mathbb C},C_0)$, where the compact homomorphism is the restriction to $C_0$ of the fine Levi projection $Q\to L_f$. Let $\rho_f$ be the representation on $C_f$ transported from $\rho$. For all real-linear outer and inner parameters $\nu,\mu:\mathbb R^2\to\mathbb C$, the compact equivalence
```math
E:I_M^K(I_{C_0}^M(\rho))\longrightarrow I_{C_f}^K(\rho_f),\qquad (Eu)(k)=u(k)(1),
```
intertwines the successive normalized ambient action and the direct normalized ambient action at the parameter
```math
(x,y,z)\longmapsto\nu(x,y+z)+\mu(y,z).
```
The direct action is uniquely determined by compact covariance, the actual compact differential, and normalized parabolic evaluation at the identity. The evaluation identity holds on the original weighted flag parabolic. The conclusion includes all orthogonal components and empty blocks and requires no finite generation of the intermediate induced space.

**Proof.** Use the original compact transitivity isomorphism and the identification $C_f\simeq C_0$, which acts by the identity on the underlying equivariant functions. The successive ambient actions exist by the preceding normalized action theorem. Write $q(w)=w(1)$ for evaluation on $I_{C_0}^M(\rho)$ and $j:N\to P$ for the inclusion of the nested realization $N$ of the fine parabolic into $P$. Let $\delta_P$ and $\delta_N$ denote the outer and fine normalized inducing Lie algebra actions on their respective coefficient spaces. For $Y\in\mathrm{Lie}(N)$, composition of inclusion differentials gives the ambient tangent direction, and the normalized coefficient identity gives $q\delta_P(1\otimes dj(Y))=\delta_N(1\otimes Y)q$. Transport the successive ambient action along $E$. Compact covariance and compact differentiation are preserved, and the coefficient identity gives the fine parabolic evaluation of the transported action.

The nested subgroup and weighted flag parabolic are smoothly isomorphic by the identity on ambient matrices. Differentiating their commuting inclusion diagram and using the pullback identity for the fine normalized inducing action gives the equivalent evaluation on $P_f$. Finally, the nested parabolic and orthogonal tangent images span $\mathrm{Lie}(G)$. The naturality theorem for compact induction, applied to the identity compact intertwiner, proves uniqueness of the direct action. $\square$

**Scope.** This theorem concerns the original nested real general linear parabolics. Finite generation, identification with the rational and classified standard modules, and the corresponding results for the other real classical groups remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
