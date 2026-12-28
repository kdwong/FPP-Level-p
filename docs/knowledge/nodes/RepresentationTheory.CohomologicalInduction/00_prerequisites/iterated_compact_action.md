---
id: classical_fpp.iterated_compact_action
title: Normalized iterated compact Lie actions
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.nested_levi_action
- classical_fpp.inducing_evaluation
- classical_fpp.nested_compact_stages
source:
  spans:
  - artifact: proof-classicalfpp-iteratedcompactlieaction
    locator: line 78, ClassicalFPP.MatrixNormalization.exists_iteratedNormalizedCompactLieActions
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SmoothParabolicCompactCompatibility
  - ClassicalFPP.CoinducedDomainEquiv
  - ClassicalFPP.CoinducedDomainAction
  - ClassicalFPP.FineFlagInducingCharacter
  - ClassicalFPP.CompactActionEquivTransport
  - ClassicalFPP.CoinducedCompatibleDomainEquiv
  - ClassicalFPP.SmoothTwoBlockCompactAction
  - ClassicalFPP.IteratedCompactLieAction
  declarations:
  - ClassicalFPP.NormalizedParabolic.normalizedInducingCompactCompatibility_of_differential
  - ClassicalFPP.CompactSections.coinducedDomainEquiv
  - ClassicalFPP.CompactSections.compactInducedDomainEquiv
  - ClassicalFPP.CompactSections.compactInducedDomainEquiv_apply
  - ClassicalFPP.CompactSections.compactInducedDomainEquiv_symm_apply
  - ClassicalFPP.CompactSections.exists_compactInducedDomainLieAction
  - ClassicalFPP.MatrixNormalization.fineFlagNormalizedCharacter
  - ClassicalFPP.MatrixNormalization.contMDiff_fineFlagNormalizedCharacter
  - ClassicalFPP.MatrixNormalization.fineFlagNormalizedCharacter_comp_flag
  - ClassicalFPP.MatrixNormalization.fineFlagNormalizedCharacter_comp_compact_eq_one
  - ClassicalFPP.MatrixNormalization.fineFlagLeviRetraction_comp_compact
  - ClassicalFPP.MatrixNormalization.fineFlagNormalizedInducingAction_pullback
  - ClassicalFPP.CompactSections.exists_compactLieAction_of_equiv
  - ClassicalFPP.CompactSections.coinducedCompatibleDomainEquiv
  - ClassicalFPP.CompactSections.compactInducedCompatibleDomainEquiv
  - ClassicalFPP.CompactSections.compactInducedCompatibleDomainEquiv_apply
  - ClassicalFPP.MatrixNormalization.HasSmoothTwoBlockCompactLieAction
  - ClassicalFPP.MatrixNormalization.exists_smoothTwoBlockCompactLieAction
  - ClassicalFPP.MatrixNormalization.exists_iteratedNormalizedCompactLieActions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized iterated compact Lie actions

**Definition.** Let $J=A\sqcup D$ and $D=B\sqcup C$ be decompositions of finite ordered sets. In $G=\mathrm{GL}(\mathbb R^J)$, let $P$ preserve $\mathbb R^A$, let $R\subseteq P$ preserve $\mathbb R^A\subseteq\mathbb R^A\oplus\mathbb R^B$, and let $L$ and $L_f$ be the corresponding two-block and three-block diagonal Levi subgroups. Put $K=\mathrm O(\mathbb R^J)$, $M=L\cap K$, $Q=R\cap L$ and $C_0=Q\cap M$. Write $p:P\to L$ and $q:Q\to L_f$ for the original Levi projections. For a real Lie group $H$, write $\mathfrak h_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(H)$.

For a homomorphism $i:H\to H'$ and a complex representation $\rho$ of $H$, denote by $I_H^{H'}(\rho)$ the smooth locally finite part of the right translation representation on functions satisfying $f(i(h)x)=\rho(h)f(x)$. A representation is smooth locally finite if every vector belongs to a finite-dimensional invariant subspace with smooth matrix coefficients. For a smooth character $\chi$ and a Levi Lie algebra representation $\eta$, put $N(p,\chi,\eta)(X)=\eta(dp_{\mathbb C}X)+d\chi_{\mathbb C}(X)\operatorname{id}$.

**Theorem.** Let $(V,\rho,\sigma)$ be a Harish–Chandra module for $(\mathfrak l_{f,\mathbb C},C_0)$ with compact homomorphism $q|_{C_0}$. For every real-linear parameter $\mu:\mathbb R^2\to\mathbb C$, there exists a Lie algebra representation $\tau$ of $\mathfrak l_{\mathbb C}$ on $W=I_{C_0}^M(\rho)$ satisfying compact covariance, the actual $M$ differential identity, and the normalized $Q$ evaluation identity with character
$$
\chi_{Q,\mu}(g)=\kappa_Q(g)\exp\!\left(\mu(\log|\det g_B|,\log|\det g_C|)\right).
$$
Here $\kappa_Q$ is the positive half-modular character of $Q$, and $g_B,g_C$ are the original diagonal blocks. Write $\pi$ for the resulting compact representation on $W$. For every real-linear $\nu:\mathbb R^2\to\mathbb C$, there exists a Lie algebra representation $\Gamma$ of $\mathfrak g_{\mathbb C}$ on $U=I_M^K(\pi)$ such that
$$
\begin{aligned}
\Pi(k)\Gamma(X)u&=\Gamma(\operatorname{Ad}_G(k)X)\Pi(k)u,\\
\Gamma(1\otimes di_K(Z))&=d\Pi(Z),\\
\bigl(\Gamma(1\otimes di_P(Y))u\bigr)(1)
&=N(p,\chi_{P,\nu},\tau)(1\otimes Y)u(1).
\end{aligned}
$$
These identities hold for all $k\in K$, $X\in\mathfrak g_{\mathbb C}$, $Z\in\operatorname{Lie}K$, $Y\in\operatorname{Lie}P$ and $u\in U$. The maps $i_K$ and $i_P$ are the original inclusions, $\Pi$ is right translation, and
$$
\chi_{P,\nu}(g)=\kappa_P(g)\exp\!\left(\nu(\log|\det g_A|,\log|\det g_D|)\right).
$$
No finite-generation hypothesis is imposed on the intermediate space $W$. All orthogonal components and empty blocks are included. More generally, the outer construction requires only that $\pi$ be smooth locally finite, that $\tau$ restrict to $d\pi$, and that $\tau$ satisfy $M$ covariance.

The canonical fine normalized character also defines a smooth character on the original three-block flag parabolic, trivial on its full compact intersection. Its inducing differential pulls back to the original nested inducing differential on the full complexification.

**Proof.** The preceding intermediate action theorem supplies $\tau$ with the three stated properties. For the outer assertion, differentiating the original compact commutative square shows that $N(p,\chi_{P,\nu},\tau)$ restricts to the compact coefficient differential: the character is trivial on the compact intersection, so its differential vanishes there. Differentiating conjugation gives the required compact covariance. These arguments use smooth local finiteness, differential compatibility and covariance; they require no finite generation. The existing parabolic compact action theorem, applied with the original weighted parabolic and full orthogonal tangent sum, gives the ambient action. The original isomorphism $P\cap K\simeq M$ identifies its equivariant-function space with $U$ by the identity on functions. This identification preserves evaluation and compact differentiation, and hence transports all three identities to $U$.

The fine character is transported along the established identity-on-matrices isomorphism from the nested subgroup to the weighted flag parabolic. Smoothness and compact triviality follow from their nested counterparts. The smooth Levi square and the normalized inducing evaluation identity give the asserted equality on the full complexification. $\square$

**Scope.** Both successive normalized ambient actions are now constructed from the original fine Levi data. The complete comparison is proved in [normalized real general linear induction in stages](../03_bottom_layer/normalized_nested_stages.md). Finite generation and the rational and classified standard-module identifications remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
