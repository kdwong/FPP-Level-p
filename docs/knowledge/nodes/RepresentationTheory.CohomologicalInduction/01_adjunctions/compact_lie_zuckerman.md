---
id: classical_fpp.compact_lie_zuckerman
title: Compact Lie algebra restriction of right cohomological induction
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_tangent_conjugation
- classical_fpp.lie_restriction_induction
- classical_fpp.rational_point_separation
- classical_fpp.right_cohomological_induction
- classical_fpp.relative_pair_coefficients
source:
  spans:
  - artifact: proof-classicalfpp-rightcohomologicalrelativemultiplicity
    locator: line 42, ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInduction_compactHomIsoRelativeCohomology
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LieInductionCompactBaseChange
  - ClassicalFPP.CompactCartanPair
  - ClassicalFPP.CartanCompactLiePairs
  - ClassicalFPP.CompactLeviTangentPair
  - ClassicalFPP.RightCohomologicalRelativeMultiplicity
  declarations:
  - ClassicalFPP.RationalInduction.zuckermanLieRestrictionIso_homEquiv_symm
  - ClassicalFPP.CartanPair.compactLiePair
  - ClassicalFPP.CartanPair.compactLiePair_full
  - ClassicalFPP.ProperThetaStableParabolic.compactLieAtLeviGroup
  - ClassicalFPP.ProperThetaStableParabolic.compactLiePairRestriction
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviTangentPair
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviTangentPair_full
  - ClassicalFPP.ProperThetaStableParabolic.compactLieAtLeviGroup_adjoint_differential
  - ClassicalFPP.ProperThetaStableParabolic.zuckermanDerived_compactLieIso
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInduction_compactLieIso
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInduction_compactHomIsoRelativeCohomology
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact Lie algebra restriction of right cohomological induction

**Lemma.** Let $(\mathfrak g,K)$ be the algebraic Cartan pair, let $\mathfrak k$ be its compact Lie algebra, and let $M=L\cap K$ be the compact Levi group of a proper $\theta$-stable parabolic $\mathfrak q$. Suppose that complex points separate the coordinate Hopf algebras of $K$ and $M$. There are compatible algebraic pairs $(\mathfrak k,K)$ and $(\mathfrak k,M)$. For a Levi pair module $Z$, write $C_{\mathfrak q}(Z)$ for its normalized parabolic coinduction, and write $\Gamma_{\mathfrak k}$ for the Zuckerman functor along $M\to K$ at fixed Lie algebra $\mathfrak k$. For every $j\geq 0$, the normalized right cohomologically induced module $\mathcal R^j_{\mathfrak q}(Z)$ satisfies
$$
\operatorname{Res}^{K}_{\mathfrak k}\mathcal R^j_{\mathfrak q}(Z)
\simeq
R^j\Gamma_{\mathfrak k}\bigl(\operatorname{Res}^{M}_{\mathfrak k} C_{\mathfrak q}(Z)\bigr).
$$

**Proof.** The tangent inclusion of $K$ has image $\mathfrak k$ and intertwines algebraic conjugation. Hence $\mathfrak k$ is stable under evaluation of the adjoint coaction at every complex point of $K$. Separation by points gives a rational subcomodule and thus the compact pair $(\mathfrak k,K)$. Restrict its coaction to $M$ and compose the tangent inclusion with the differential of $M\to K$. This gives $(\mathfrak k,M)$ and a compatible square with $(\mathfrak g,K)$ and $(\mathfrak g,M)$. The natural comparison for derived Zuckerman induction and Lie restriction, evaluated on $C_{\mathfrak q}(Z)$, gives the displayed isomorphism. $\square$

**Lemma.** Under the hypotheses of the preceding lemma, let $\mathfrak m$ be the image of the tangent inclusion of $M$ in $\mathfrak k$. Then $(\mathfrak m,M)$ is an algebraic subpair of $(\mathfrak k,M)$ and its tangent inclusion is surjective. The adjoint coaction of $(\mathfrak k,M)$ differentiates to the adjoint Lie action.

**Proof.** Algebraic conjugation preserves the image of the tangent inclusion of $M$ in $\mathfrak g$. The inclusion $\mathfrak k\subseteq\mathfrak g$ intertwines the adjoint coactions. Thus the image in $\mathfrak k$ is also stable under each point action of $M$ and acquires the rational subcomodule structure. The map onto this image is surjective by definition. The formula for the differentiated adjoint action follows by applying the inclusion $\mathfrak k\subseteq\mathfrak g$ and using the formula in $\mathfrak g$. $\square$

**Lemma.** In the same setting, suppose $K$ and $M$ are linearly reductive. Let $T$ be a finite-dimensional $(\mathfrak k,K)$-module and let $T_M$ be its restriction to $(\mathfrak k,M)$. Set $V=\operatorname{Res}^{M}_{\mathfrak k}C_{\mathfrak q}(Z)$. Then for every $j\geq 0$ there is a complex linear isomorphism
$$
\operatorname{Hom}_{(\mathfrak k,K)}
\bigl(T,\operatorname{Res}^{K}_{\mathfrak k}\mathcal R^j_{\mathfrak q}(Z)\bigr)
\simeq
H^j(\mathfrak k,M;V\otimes T_M^\vee),
$$
where $T_M^\vee$ is the contragredient and the cohomology is computed by equivariant relative Chevalley–Eilenberg cochains on $\bigwedge^\bullet(\mathfrak k/\mathfrak m)$.

**Proof.** The compact Lie restriction isomorphism identifies the Hom space with the corresponding Hom space into $R^j\Gamma_{\mathfrak k}(V)$. The relative projective resolution of the restricted type $T_M$ computes this space. Tensor–Hom adjunction expresses its cochain complex as the relative Chevalley–Eilenberg complex with coefficients $V\otimes T_M^\vee$. $\square$

At degree zero, the ordinary restriction comparison also preserves the maps obtained from the Zuckerman adjunction. More precisely, let $W$ be an ambient pair module, let $Y$ be a coefficient for the compact Levi group, and let $f:W\to\Gamma(Y)$. Restrict $f$ to the compact Lie algebra and compose with the canonical restriction isomorphism. Applying the compact Zuckerman adjunction then gives the same underlying complex linear map as applying the ambient Zuckerman adjunction directly to $f$. This follows by expressing both maps through their adjunction counits and using the verified counit identity for Lie restriction.
