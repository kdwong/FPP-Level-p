---
id: classical_fpp.nested_levi_action
title: The original intermediate normalized Levi action
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.inducing_evaluation
- classical_fpp.nested_compact_stages
- classical_fpp.levi_inducing_stages
source:
  spans:
  - artifact: proof-classicalfpp-nestedlevicompactaction
    locator: line 128, ClassicalFPP.MatrixNormalization.exists_normalizedNestedLeviCompactLieAction
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ProductTangentSpan
  - ClassicalFPP.MatrixLeviUnits
  - ClassicalFPP.NestedLeviTangent
  - ClassicalFPP.NestedLeviCompactAction
  declarations:
  - ClassicalFPP.MatrixNormalization.surjective_productParabolicCompact_tangentSum
  - ClassicalFPP.MatrixNormalization.matrixLeviUnitsEquiv
  - ClassicalFPP.MatrixNormalization.contMDiff_matrixLeviUnitsEquiv
  - ClassicalFPP.MatrixNormalization.injective_matrixLeviUnitsDifferential
  - ClassicalFPP.MatrixNormalization.contMDiff_twoBlockLeviCompactEquivAll
  - ClassicalFPP.MatrixNormalization.nestedLeviStageEquiv_inclusion
  - ClassicalFPP.MatrixNormalization.twoBlockLeviCompactEquiv_inclusion
  - ClassicalFPP.MatrixNormalization.surjective_nestedLeviCompact_tangentSum
  - ClassicalFPP.MatrixNormalization.HasNestedLeviCompactLieAction
  - ClassicalFPP.MatrixNormalization.exists_nestedLeviCompactLieAction
  - ClassicalFPP.MatrixNormalization.exists_normalizedNestedLeviCompactLieAction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The original intermediate normalized Levi action

**Definition.** Fix identifications $J\simeq A\sqcup D$ and $D\simeq B\sqcup C$ of finite ordered sets. Let $P\subseteq\mathrm{GL}(\mathbb R^J)$ preserve $\mathbb R^A$, let $R\subseteq P$ preserve $\mathbb R^A\subseteq\mathbb R^A\oplus\mathbb R^B$, and let $L$ and $L_f$ be the original two-block and three-block diagonal Levi subgroups. Set
$$
K=\mathrm O(\mathbb R^J),\qquad M=L\cap K,\qquad Q=R\cap L,\qquad C_0=Q\cap M.
$$
Write $q:Q\to L_f$ for the original fine Levi retraction restricted to $Q$, and $i_Q:Q\to L$, $i_M:M\to L$ and $i_C:C_0\to Q$ for the original inclusions. For a real Lie group $H$, put $\mathfrak h_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(H)$.

Let $\rho$ be a smooth locally finite complex representation of $C_0$ on $V$. Define $W=I_{C_0}^M(\rho)$ to be the smooth locally finite part of the right translation representation on functions $f:M\to V$ satisfying $f(cm)=\rho(c)f(m)$. Smooth local finiteness means that each vector lies in a finite-dimensional invariant subspace with smooth matrix coefficients. Let $\pi$ denote the resulting representation of $M$ on $W$. For a smooth character $\chi:Q\to\mathbb C^\times$ and a Lie algebra representation $\sigma$ of $(\operatorname{Lie}L_f)_{\mathbb C}$, put
$$
N(q,\chi,\sigma)(X)=\sigma(dq_{\mathbb C}X)+d\chi_{\mathbb C}(X)\operatorname{id}_V.
$$
The subscript $\mathbb C$ denotes complex-linear extension; $d\chi$ uses $\operatorname{Lie}(\mathbb C^\times)=\mathbb C$. Differentiation of a smooth locally finite representation is defined on its finite-dimensional smooth invariant subspaces.

**Theorem.** The original inclusion differentials satisfy
$$
di_Q(\operatorname{Lie}Q)+di_M(\operatorname{Lie}M)=\operatorname{Lie}L.
$$
The original Levi $L$ is smoothly isomorphic to the units group of its original block-diagonal real matrix algebra, so this homomorphism has injective differential.

Suppose that $(V,\rho,\sigma)$ is a Harish–Chandra module for the pair $((\operatorname{Lie}L_f)_{\mathbb C},C_0)$ with compact homomorphism $q\circ i_C$. For every real-linear $\mu:\mathbb R^2\to\mathbb C$, define
$$
\chi_\mu(g)=\kappa_Q(g)\exp\!\left(\mu(\log|\det g_B|,\log|\det g_C|)\right),
$$
where $\kappa_Q$ is the intrinsic positive half-modular character of $Q$ and $g_B,g_C$ are the two original inner diagonal blocks. Then there exists a complex Lie algebra representation
$$
\tau:(\operatorname{Lie}L)_{\mathbb C}\longrightarrow\operatorname{End}_{\mathbb C}(W)
$$
such that, for every $m\in M$, $X\in(\operatorname{Lie}L)_{\mathbb C}$, $Z\in\operatorname{Lie}M$, $Y\in\operatorname{Lie}Q$ and $f\in W$,
$$
\begin{aligned}
\pi(m)\tau(X)f&=\tau(\operatorname{Ad}_L(m)X)\pi(m)f,\\
\tau(1\otimes di_M(Z))&=d\pi(Z),\\
\bigl(\tau(1\otimes di_Q(Y))f\bigr)(1)
&=N(q,\chi_\mu,\sigma)(1\otimes Y)f(1).
\end{aligned}
$$
All compact components and empty blocks are included. The coefficient space $V$ requires no topology. No finite-generation hypothesis is imposed on $W$.

More generally, the same conclusion holds with any inducing action $\delta:\mathfrak q_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$ in place of $N(q,\chi_\mu,\sigma)$, provided $\rho$ is smooth locally finite and
$$
\delta(1\otimes di_C(Z))=d\rho(Z),\qquad
\delta(1\otimes\operatorname{Ad}_Q(c)Y)\rho(c)v
=\rho(c)\delta(1\otimes Y)v
$$
for every $Z\in\operatorname{Lie}C_0$, $c\in C_0$, $Y\in\operatorname{Lie}Q$ and $v\in V$.

**Proof.** The original identifications
$$
L\simeq\mathrm{GL}(\mathbb R^A)\times\mathrm{GL}(\mathbb R^D),\qquad
Q\simeq\mathrm{GL}(\mathbb R^A)\times P_{B,C},\qquad
M\simeq\mathrm O(\mathbb R^A)\times\mathrm O(\mathbb R^D)
$$
are smooth in both directions, including empty factors; $P_{B,C}$ is the original inner parabolic preserving $\mathbb R^B\subseteq\mathbb R^D$. Their diagrams with the original subgroup inclusions commute. The inner weighted parabolic–orthogonal tangent sum spans $\operatorname{Lie}(\mathrm{GL}(\mathbb R^D))$. Adjoin the full first general linear factor and choose the first compact tangent component to be zero. Differentiating the original diagrams proves the tangent sum in $L$.

The original matrix Levi is the units group of its block-diagonal matrix algebra: the forward map regards the original matrix and its inverse as elements of that algebra, and the inverse is the original matrix inclusion. These continuous homomorphisms are smooth. Their differentiated isomorphism supplies the required faithful differential.

For the general assertion, apply the established existence theorem for the original parabolic compact Lie action with ambient group $L$, parabolic subgroup $Q$, compact subgroup $M$, and the just-proved tangent sum. The stated compatibility and covariance of $\delta$ are precisely its coefficient hypotheses. The theorem yields $\tau$ and the three displayed identities.

For the normalized assertion, $\chi_\mu$ is smooth and trivial on $C_0$, by the established canonical compact character restriction. The Harish–Chandra compatibility of $\rho$ and $\sigma$ therefore gives compact differential compatibility and covariance for $N(q,\chi_\mu,\sigma)$. Apply the general assertion. $\square$

**Scope.** The intermediate normalized ambient action is now constructed from the original fine Levi data. Its defining evaluation identity supplies the hypothesis in the proved normalized evaluation-in-stages theorem. The subsequent outer normalized action is now constructed in [normalized iterated compact Lie actions](../00_prerequisites/iterated_compact_action.md), using only the established smooth compact properties of the intermediate space. Comparison of the complete iterated and direct ambient actions, finite generation, and rational and classified standard-module identifications remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
