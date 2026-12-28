---
id: classical_fpp.external_discrete_series_induction
title: The supplied discrete-series and prescribed-quotient assertions
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.external_bottom_layer_statement
- classical_fpp.external_ordinary_induction_statement
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 21, Lemma 4.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.OrdinaryComparisonGeometry
  - ClassicalFPP.OrdinaryInductionGeometry
  - ClassicalFPP.ExternalDiscreteSeriesInduction
  - ClassicalFPP.ExternalRankOneDiscreteSeries
  - ClassicalFPP.ExternalRealFineLanglandsQuotient
  - ClassicalFPP.ExternalLinearDiscreteSeriesClassification
  - ClassicalFPP.ExternalSymplecticClassification
  declarations:
  - ClassicalFPP.OrdinaryInduction.SRV.CartanGeometry
  - ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
  - ClassicalFPP.OrdinaryInduction.SRV.HalfRootData
  - ClassicalFPP.OrdinaryInduction.SRV.HalfRootData.tau
  - ClassicalFPP.OrdinaryInduction.SRV.HalfRootData.Proposition42ForwardStatement
  - ClassicalFPP.OrdinaryInduction.SRV.HalfRootData.Theorem43QuotientStatement
  - ClassicalFPP.OrdinaryInduction.SRV.HalfRootData.prescribed_quotient_of_srv43
  - ClassicalFPP.OrdinaryInduction.Proposition42RankOneStatement
  - ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.RealLanglandsRealizationStatement
  - ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
  - ClassicalFPP.OrdinaryInduction.SRV.SymplecticClassificationStatements
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

**Definition.** The following are the forward algebraic assertion of the separately supplied SR–V [SV98, Prop. 4.2] and the prescribed-quotient assertion of the separately supplied [SV98, Thm. 4.3]. They are reusable outside [Lemma 4.4](../../../paper/04.md#L42) and occur as explicit hypotheses. No axiom asserting them is introduced.

**Notation.** Let $G$ be a real semisimple group with Cartan involution $\theta$ and maximal compact subgroup $K$. Fix a compact parameter $\lambda_a=\lambda_a(\mu)$ obtained from a genuine compact highest weight by the chamber projection. Put $L=G(\lambda_a)$ and let $\mathfrak q=\mathfrak l+\mathfrak u$ be the corresponding $\theta$-stable parabolic. Choose a maximally split Cartan subgroup $H=TA$ of $L$, and write $Z_G(A)=MA$. All compact subgroups below include their finite components. Let $\rho_U$ be half the Cartan trace on $\mathfrak u$, and let $\rho_M$ be half the Cartan trace on the compact-Cartan nilradical in $\mathfrak m$, positive for $\lambda_a$.

An inducing representation is called fine of weight $\eta$ if it is finite-dimensional and irreducible and its Cartan differential is the scalar functional $\eta$. Compact characters are extended trivially over the connected split center. Let $C_M$ denote the actual normalized compact-Cartan cohomological induction, in its middle compact degree, to the full Levi $MA$.

**Definition.** Choose one root from each nonimaginary $\theta$-pair in $\Delta(\mathfrak u,\mathfrak h)$. Restrict the adjoint action on their direct sum to the full compact Cartan $T$. Let $\tau$ be its determinant character, extended trivially over $A$. Thus $\tau$ retains the actual compact character, including every finite component.

**External assertion (SR–V 4.2, forward form).** The actual character satisfies
$$
d\tau=\rho_U-\rho_M.
$$
For every fine $\gamma_q$ of weight $\lambda_a-\rho_U$, put
$$
\gamma=C_M(\gamma_q\otimes\tau).
$$
Then this actual cohomologically induced module is an irreducible Harish–Chandra module, extended trivially over the connected split center of $MA$. Moreover $\gamma_q\otimes\tau$ has differential $\lambda_a-\rho_M$. These are the algebraic forward conclusions of the discrete-series correspondence used here; an independent analytic classification of every discrete-series representation is not claimed in Lean.

**External assertion (SR–V 4.3, prescribed-quotient form).** Fix an irreducible $(\mathfrak g,K)$-module $X$ and its actual selected Levi correspondent $Z_a$ under [Theorem 2.3](../../../paper/02.md#L35). Let $\gamma_q$ be fine of weight $\lambda_a-\rho_U$. Choose a real parabolic $P=MAN$ such that $\operatorname{Re}\nu$ is dominant for its split positive roots, and put $N_q=N\cap L$. Suppose that the fine principal-series Langlands realization is given by a surjective morphism
$$
\operatorname{Ind}_{TAN_q}^{L}(\gamma_q\otimes\nu)\longrightarrow Z_a.
$$
Then there is a surjective morphism
$$
\operatorname{Ind}_{MAN}^{G}(\gamma\otimes\nu)\longrightarrow X,
\qquad \gamma=C_M(\gamma_q\otimes\tau),
$$
with normalized induction throughout. The same $\nu$ and the same prescribed $X$ occur. Zero coordinates of $\nu$ are allowed, and uniqueness of an irreducible quotient at zero is not asserted. This is the quotient conclusion of [SR–V [SV98, Thm. 4.3]](https://emis.de/ft/50746#page=24).

**Proposition.** If $\gamma\simeq D$ is an actual isomorphism of Levi representations, then the same $X$ is a quotient of $\operatorname{Ind}_{MAN}^{G}(D\otimes\nu)$, with the unchanged $\nu$.

**Proof.** Apply the ordinary-induction functor at the fixed split character $\nu$ to the given isomorphism. Compose its inverse with the prescribed quotient map onto $X$. An isomorphism and a surjective map have surjective composite. $\square$

**Geometric hypotheses.** The supplied assertions are stated over genuine Cartan and induction data. The ordinary Levi is the actual centralizer of a real split element; the common Cartan is its intersection with $L$. Within this fixed split Cartan, the real parabolic may be chosen after $\nu$, subject to retaining the same Levi and making $\operatorname{Re}\nu$ dominant. The three parabolics are the corresponding actual Lie intersections, and their projections agree with the ambient inclusions. Compact coordinate kernels are the scheme-theoretic stabilizer ideals of the actual split element and compact grading. Both ordinary character families use the same Killing-orthogonal split projection. The character $\tau$ is constructed from the actual selected root-space coaction. None of these geometric conditions assumes an isomorphism between induced representations.

**Scope.** The definitions and the displayed deductions pass Lean verification. The assertions remain authorized external hypotheses. The subsequently authorized joint Langlands realization is recorded separately in `ClassicalFPP.ExternalFineLanglandsQuotient`: the fine character, continuous parameter and real parabolic are chosen jointly; the full compact restrictions, the selected Levi representation and its actual quotient map are retained. The generic deduction and its central specialization have separate ordinary Lean checks. This new existence assertion is an explicit reusable external hypothesis, and is no longer an additional theorem required of [Lemma 4.4](../../../paper/04.md#L42). The additionally authorized real Langlands realization and direct linear discrete-series classification are stated in `ExternalRealFineLanglandsQuotient` and `ExternalLinearDiscreteSeriesClassification`. Their specializations to the original symplectic geometry are collected in `ExternalSymplecticClassification`. The complete application to the same prescribed coefficient, including its full $D_2$ plane action and its exact sign lines, is proved by `ClassicalFPP.SectionFour.original_lemma44`; see [the complete statement](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/lemma44-statement.md). The stronger whole-module cohomological isomorphism in SR–V 4.3 is not an additional external assumption here. The separate `Proposition42RankOneStatement` records the actual two rank-one Cartan inductions and their lowest circle weights $2$ and $-2$.
