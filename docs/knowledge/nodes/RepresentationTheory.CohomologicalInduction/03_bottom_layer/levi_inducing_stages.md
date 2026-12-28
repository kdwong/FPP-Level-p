---
id: classical_fpp.levi_inducing_stages
title: Original Levi retractions and normalized inducing Lie actions in stages
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.nested_block_lie_groups
- classical_fpp.nested_block_characters
source:
  spans:
  - artifact: proof-classicalfpp-nestedleviinducingstages
    locator: line 200, ClassicalFPP.MatrixNormalization.normalizedNestedInducingLieAction_stages
lean:
  repository: fpp
  modules:
  - ClassicalFPP.MatrixLeviStages
  - ClassicalFPP.NormalizedInducingStages
  - ClassicalFPP.NestedLeviStage
  - ClassicalFPP.ModularCharacterEquiv
  - ClassicalFPP.NestedLeviInducingStages
  declarations:
  - ClassicalFPP.MatrixNormalization.matrixLevi_mem_iff
  - ClassicalFPP.MatrixNormalization.matrixLevi_le_of_refines
  - ClassicalFPP.MatrixNormalization.matrixRetraction_mem_parabolic
  - ClassicalFPP.MatrixNormalization.matrixParabolicInLevi
  - ClassicalFPP.MatrixNormalization.matrixStageProjection
  - ClassicalFPP.MatrixNormalization.matrixStageRetraction
  - ClassicalFPP.MatrixNormalization.matrixStageSection
  - ClassicalFPP.MatrixNormalization.matrixStageRetraction_projection
  - ClassicalFPP.MatrixNormalization.matrixStageRetraction_section
  - ClassicalFPP.MatrixNormalization.matrixStageProjection_surjective
  - ClassicalFPP.MatrixNormalization.nestedBlockWeights_refines_outer
  - ClassicalFPP.MatrixNormalization.matrixStageProjection_nested_preimage
  - ClassicalFPP.NormalizedParabolic.normalizedInducingLieAction_comp
  - ClassicalFPP.MatrixNormalization.nestedLeviStageEquiv
  - ClassicalFPP.MatrixNormalization.nestedLeviStageEquiv_coe
  - ClassicalFPP.MatrixNormalization.nestedLeviStageProjection
  - ClassicalFPP.MatrixNormalization.nestedLeviStageProjection_eq
  - ClassicalFPP.MatrixNormalization.nestedLeviStageProjection_surjective
  - ClassicalFPP.MatrixNormalization.nestedLeviStageSecond
  - ClassicalFPP.MatrixNormalization.nestedLeviStageSecond_projection
  - ClassicalFPP.MatrixNormalization.nestedLeviStageRetraction_projection
  - ClassicalFPP.NormalizedParabolic.modularCharacter_equiv
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_equiv
  - ClassicalFPP.MatrixNormalization.locallyCompactSpace_nestedLeviStage
  - ClassicalFPP.MatrixNormalization.secondCountableTopology_nestedLeviStage
  - ClassicalFPP.MatrixNormalization.nestedLeviStageChartedSpace
  - ClassicalFPP.MatrixNormalization.lieGroup_nestedLeviStage
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedLeviStageEquiv
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedLeviStageProjection
  - ClassicalFPP.MatrixNormalization.contMDiff_matrixStageRetraction_nested
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedLeviStageSecond
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedFineLeviRetraction
  - ClassicalFPP.MatrixNormalization.halfModularCharacter_nestedLeviStage
  - ClassicalFPP.MatrixNormalization.normalizedLeviStageCharacter_eq
  - ClassicalFPP.MatrixNormalization.contMDiff_normalizedLeviStageCharacter
  - ClassicalFPP.MatrixNormalization.nestedNormalizedCharacter_stages
  - ClassicalFPP.MatrixNormalization.normalizedNestedInducingLieAction_stages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Original Levi retractions and normalized inducing Lie actions in stages

**Definition.** For finite-dimensional real Lie groups $H,T$, a smooth homomorphism $f:H\to T$, a smooth character $\chi:H\to\mathbb C^\times$, and a complex Lie algebra action $\sigma:\operatorname{Lie}(T)_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$, define $\mathcal N(f,\chi;\sigma)$ by complex-linear extension of
$$
\mathcal N(f,\chi;\sigma)(1\otimes X)
=\sigma(1\otimes df(X))+d\chi(X)\operatorname{id}_V.
$$
Here $\operatorname{Lie}(T)_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(T)$, and $\operatorname{Lie}(\mathbb C^\times)=\mathbb C$ in the character differential. Since $d\chi$ annihilates brackets, this extension is a Lie algebra action. The complex vector space $V$ is arbitrary.

**Theorem.** Let $H,T,S$ be finite-dimensional real Lie groups and $V$ a complex vector space. For smooth homomorphisms $H\xrightarrow{f}T\xrightarrow{g}S$, smooth characters $\chi:H\to\mathbb C^\times$, $\psi:T\to\mathbb C^\times$, and a complex Lie algebra action $\sigma$ of $\operatorname{Lie}(S)_{\mathbb C}$ on $V$,
$$
\mathcal N(g\circ f,\chi(\psi\circ f);\sigma)
=\mathcal N(f,\chi;\mathcal N(g,\psi;\sigma)).
$$

Let $J\simeq A\sqcup D$ and $D\simeq B\sqcup C$ be identifications of finite ordered sets. Let $P\subset\mathrm{GL}(\mathbb R^J)$ preserve $\mathbb R^A$, and let $R\subset P$ also preserve $\mathbb R^A\oplus\mathbb R^B$. Let $L,L_1$ be their original block-diagonal Levi subgroups and $r_P:P\to L$, $r_R:R\to L_1$ their original Levi retractions. Put $D_0=R\cap L$. Restriction gives smooth surjections
$$
R\xrightarrow{p}D_0\xrightarrow{q}L_1,
\qquad q\circ p=r_R,
$$
where $p=r_P|_R$ and $q=r_R|_{D_0}$. The original inclusion $L_1\to D_0$ is a section of $q$. Moreover, $R=r_P^{-1}(D_0)$ inside $P$, and the original diagonal map identifies $D_0$ smoothly with $\mathrm{GL}(\mathbb R^A)\times P'$, where $P'\subset\mathrm{GL}(\mathbb R^D)$ preserves $\mathbb R^B$.

For $H\in\{R,P,D_0,P'\}$ and a left Haar measure $m_H$, define $\Delta_H$ by $(R_h)_*m_H=\Delta_H(h)m_H$, with $R_h(x)=xh$, and put $\kappa_H=\Delta_H^{1/2}>0$. Topological group isomorphisms between locally compact second-countable Hausdorff groups preserve these characters. Consequently, if $s:D_0\to P'$ is the original second block projection, then $\kappa_{D_0}=\kappa_{P'}\circ s$.

Write $\ell_P$ and $\ell_{P'}$ for the logarithmic absolute determinants of their two original diagonal blocks, and $\ell_R$ for the three original block logarithms. For arbitrary real-linear $\nu,\mu:\mathbb R^2\to\mathbb C$, put
$$
\zeta(x,y,z)=\nu(x,y+z)+\mu(y,z),\quad
\chi=\left.\kappa_Pe^{\nu\circ\ell_P}\right|_R,\quad
\psi=\kappa_{D_0}e^{\mu\circ\ell_{P'}\circ s}.
$$
Then, for every complex Lie algebra action $\sigma$ of $\operatorname{Lie}(L_1)_{\mathbb C}$,
$$
\mathcal N(r_R,\kappa_Re^{\zeta\circ\ell_R};\sigma)
=\mathcal N(p,\chi;\mathcal N(q,\psi;\sigma)).
$$
No topology or finite-dimensionality is imposed on $V$. Empty blocks and all central parameters are included.

**Proof.** The chain rule gives $d(g\circ f)=dg\circ df$. At the identity, the product rule gives $d(\chi(\psi\circ f))=d\chi+d\psi\circ df$. Substitution in the definition proves the first identity on $1\otimes X$, and complex linearity proves it everywhere.

The original matrix Levi retraction retains precisely the equal-weight entries. Equality of fine weights implies equality of outer weights. Thus successive outer and fine retractions equal the fine retraction. The original Levi inclusions give the sections and surjectivity. Restricting the original diagonal-block isomorphism gives the stated smooth identification of $D_0$ and the inverse-image identity.

Push a left Haar measure forward under a topological group isomorphism. Right translation commutes with that pushforward, so the modular character is preserved; positive square roots give the half-modular assertion. The modular character of a product is the product of the two characters, and the general linear factor is unimodular. Hence $\kappa_{D_0}=\kappa_{P'}\circ s$. The previously proved nested character identity now gives $\kappa_Re^{\zeta\circ\ell_R}=\chi(\psi\circ p)$. Apply the first identity with $f=p$ and $g=q$. $\square$

**Scope.** These identities concern the inducing Lie actions on the original coefficient space. Comparison of the ambient induced actions on the direct and iterated compact realizations remains outstanding, as do finite generation, rational compact and classified standard-module comparisons, and the long-intertwiner assertions. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
