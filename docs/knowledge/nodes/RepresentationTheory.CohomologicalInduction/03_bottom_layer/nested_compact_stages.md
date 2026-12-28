---
id: classical_fpp.nested_compact_stages
title: Original compact transitivity and arbitrary weighted parabolic tangent sums
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.levi_inducing_stages
- classical_fpp.nested_block_lie_groups
- classical_fpp.compact_transitivity
source:
  spans:
  - artifact: proof-classicalfpp-nestedlevicompactatlas
    locator: line 89, ClassicalFPP.MatrixNormalization.normalizedLeviStageCharacter_comp_compact_eq_one
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactDifferentialIntertwining
  - ClassicalFPP.NestedCompactStages
  - ClassicalFPP.WeightedParabolicTangent
  - ClassicalFPP.NestedLeviCompactAtlas
  declarations:
  - ClassicalFPP.CompactSections.IntertwinesSmoothDifferentials
  - ClassicalFPP.CompactSections.intertwinesSmoothDifferentials
  - ClassicalFPP.MatrixNormalization.nestedLeviCompactEquiv
  - ClassicalFPP.MatrixNormalization.nestedLeviCompactEquiv_coe
  - ClassicalFPP.MatrixNormalization.nestedCompactStageInclusion
  - ClassicalFPP.MatrixNormalization.nestedCompactStageInclusion_comp
  - ClassicalFPP.MatrixNormalization.nestedLeviCompactEquiv_projection
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedCompactStageMaps
  - ClassicalFPP.MatrixNormalization.nestedCompactTransitivity
  - ClassicalFPP.MatrixNormalization.nestedCompactTransitivity_apply
  - ClassicalFPP.MatrixNormalization.nestedCompactTransitivity_symm_apply
  - ClassicalFPP.MatrixNormalization.nestedCompactTransitivity_differential
  - ClassicalFPP.MatrixNormalization.exists_weightedParabolic_skew_decomposition
  - ClassicalFPP.MatrixNormalization.surjective_weightedParabolicOrthogonal_tangentSum
  - ClassicalFPP.MatrixNormalization.nestedLeviCompactChartedSpace
  - ClassicalFPP.MatrixNormalization.lieGroup_nestedLeviCompact
  - ClassicalFPP.MatrixNormalization.compactSpace_nestedLeviCompact
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedLeviCompactMaps
  - ClassicalFPP.MatrixNormalization.nestedLeviCompactEquiv_blocks
  - ClassicalFPP.MatrixNormalization.normalizedLeviStageCharacter_comp_compact_eq_one
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Original compact transitivity and arbitrary weighted parabolic tangent sums

**Definition.** Let $C$ be a group, $K$ a finite-dimensional real Lie group, $i:C\to K$ a homomorphism, and $\rho$ a complex representation of $C$ on $V$. Let $I_C^K(\rho)$ be the smooth locally finite part of the right translation representation on the space of functions $f:K\to V$ satisfying $f(i(c)k)=\rho(c)f(k)$. Here smooth local finiteness means that every vector belongs to a finite-dimensional invariant subspace on which all matrix coefficients are smooth. This definition requires no topology on $V$.

For a smooth locally finite representation $\tau$, write $d\tau$ for differentiation of its orbit maps on finite-dimensional invariant subspaces. Compatibility of an intertwiner $F$ with differentiation means $F\circ d\rho(X)=d\tau(X)\circ F$ for every $X\in\operatorname{Lie}(K)$, with the real action obtained by restriction of complex scalars.

**Theorem.** Fix identifications $J\simeq A\sqcup D$ and $D\simeq B\sqcup C$ of finite ordered sets. Let $P$ be the original parabolic preserving $\mathbb R^A$, and let $R\subset P$ preserve the finer flag $\mathbb R^A\subset\mathbb R^A\oplus\mathbb R^B$. Let $L$ be the original block-diagonal Levi subgroup of $P$. Put
$$
K=\mathrm O(\mathbb R^J),\qquad M=L\cap K,\qquad C_R=R\cap K,\qquad D_0=R\cap L.
$$
The identity on ambient matrices gives a topological group isomorphism
$$
e:C_R\xrightarrow{\sim}D_0\cap M.
$$
With the original product orthogonal atlases, this isomorphism and the original inclusions $i:C_R\to M$ and $j:M\to K$ are smooth. The composition $ji$ is the original inclusion $C_R\to K$. If $p:R\to D_0$ is the restriction of the original outer Levi retraction, then $p|_{C_R}$ is the inclusion into $D_0$ through $e$.

For every complex representation $\rho$ of $C_R$, evaluation at the intermediate identity gives an isomorphism of $K$-representations
$$
E:I_M^K\bigl(I_{C_R}^M(\rho)\bigr)\xrightarrow{\sim}I_{C_R}^K(\rho),\qquad
(EF)(k)=F(k)(1),\qquad (E^{-1}f)(k)(m)=f(j(m)k).
$$
The map $E$ intertwines the original compact differentials. Write $\ell(d)=(\log|\det d_B|,\log|\det d_C|)$ for the two original inner diagonal-block logarithms and $\kappa_{D_0}$ for the intrinsic positive half-modular character of $D_0$. For every real-linear $\mu:\mathbb R^2\to\mathbb C$, the normalized character $\kappa_{D_0}e^{\mu\circ\ell}$ restricts to $1$ on $D_0\cap M$. All compact components and empty blocks are included.

Furthermore, for every integer weight function $a:J\to\mathbb Z$, let $P_a$ be the original weighted matrix parabolic, whose Lie algebra consists of matrices $Y$ with $Y_{uv}=0$ whenever $a(u)<a(v)$. The original inclusions satisfy
$$
d\iota_{P_a}(\operatorname{Lie}(P_a))+d\iota_K(\operatorname{Lie}(K))
=\operatorname{Lie}(\mathrm{GL}(\mathbb R^J)).
$$
No monotonicity of $a$ is required, including when $J$ is empty.

**Proof.** An orthogonal matrix preserving a flag also preserves the orthogonal complements of the flag members. Hence $C_R\subset L$, and the stated compact identification is the identity on ambient matrices. The original diagonal-block identifications and their orthogonal product atlases give smoothness and the asserted commutative inclusions. The outer Levi retraction fixes every element of $L$.

Apply the established smooth locally finite coinduction transitivity theorem to the original homomorphisms $i$ and $j$. Its evaluation formula and inverse are precisely the displayed formulas. Naturality of differentiation under intertwiners proves the compact differential identity. Under the original block identifications, the canonical normalized character of $D_0$ is the original inner normalized character pulled back through the second block projection. That character is trivial on the original inner compact intersection, proving the restriction assertion.

For $X\in\operatorname{Mat}_J(\mathbb R)$ define
$$
Z_{uv}=\begin{cases}
X_{uv},&a(u)<a(v),\\
-X_{vu},&a(v)<a(u),\\
0,&a(u)=a(v).
\end{cases}
$$
Then $Z^t=-Z$ and $X-Z\in\operatorname{Lie}(P_a)$. The established Lie algebra identifications retain the differentials of the original inclusions, so this decomposition proves the tangent sum. If $J$ is empty, every matrix is zero. $\square$

**Scope.** The normalized parabolic coefficient evaluation identity and intermediate normalized action are now proved in [normalized evaluation in stages](../01_adjunctions/inducing_evaluation.md) and [the intermediate Levi action](nested_levi_action.md). The complete ambient-action comparison remains to be instantiated. Finite generation and the subsequent standard-module comparisons remain open. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
