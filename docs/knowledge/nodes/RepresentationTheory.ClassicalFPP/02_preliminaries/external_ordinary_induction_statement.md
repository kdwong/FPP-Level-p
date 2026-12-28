---
id: classical_fpp.external_ordinary_induction_statement
title: The supplied fine principal-series existence assertion
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.cohom
- classical_fpp.rational_level_def
- classical_fpp.result_4_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 21, Lemma 4.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExternalOrdinaryInduction
  declarations:
  - ClassicalFPP.OrdinaryInduction.NormalizedData
  - ClassicalFPP.OrdinaryInduction.ZeroFinePrincipalData
  - ClassicalFPP.OrdinaryInduction.ZeroFinePrincipalData.Proposition41cStatement
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

**Notation.** Let $G=\operatorname{Sp}(2r,\mathbb R)$, let $K=U(r)$, and let $TAN$ be a minimal real parabolic subgroup, where $T$ is its finite compact Cartan subgroup. Write $\mathfrak a_{\mathbb C}$ for the complexified split Cartan. Let
$$
I(\gamma,\nu)=\operatorname{Ind}_{TAN}^{G}(\gamma\otimes\nu)
$$
denote normalized ordinary induction. The normalization has differential $\rho_{\mathfrak n}=\tfrac12\operatorname{tr}_{\mathfrak n}\operatorname{ad}$ and is trivial on $T$. The supplied structural data specify this actual parabolic, its split projection, and its Cartan coordinates.

**External assertion.** Let $Y$ be an irreducible Harish–Chandra module for $G$, and let $\delta$ be a prescribed lowest $K$-type of highest weight $\mu$. Let $\lambda_a(\mu)$ denote the compact parameter characterized in [Lemma 4.1](../../../paper/04.md#L7). Suppose that $\lambda_a(\mu)=0$. For every one-dimensional character $\gamma$ of $T$ occurring in $\delta|_T$, there exists $\nu\in\mathfrak a_{\mathbb C}^{*}$ such that the same module $Y$ is a subquotient of $I(\gamma,\nu)$ and has Harish–Chandra parameter $(0,\nu)$ in the specified Cartan coordinates.

This is the zero-compact-parameter consequence of [Salamanca-Riba–Vogan, Proposition 4.1(c)](https://emis.de/ft/50746#page=22) used here. It is supplied explicitly as a hypothesis. Its statement neither constructs the minimal-parabolic structural data nor asserts uniqueness of an irreducible constituent.

**Proposition.** Under this supplied assertion, suppose that $Y$ has a real infinitesimal parameter $\psi$. Then $\nu$ may be chosen so that every split coordinate is real and
$$
\{\!\{|\psi_1|,\ldots,|\psi_r|\}\!\}
=\{\!\{|\nu_1|,\ldots,|\nu_r|\}\!\}.
$$
Both multisets retain multiplicities, including zero coordinates.

**Proof.** Apply the supplied assertion to the prescribed $Y$. The resulting parameter $(0,\nu)$ and $\psi$ give the same central character of $Y$. The established symplectic central-character comparison proves reality of the split coordinates and equality of their absolute multisets. $\square$

**Scope.** This reusable statement is separate from [Lemma 4.4](../../../paper/04.md#L42). The separately authorized SR–V [SV98, Prop. 4.2] and [SV98, Thm. 4.3] require further assertions concerning the actual discrete-series representations and their ordinary induction.
