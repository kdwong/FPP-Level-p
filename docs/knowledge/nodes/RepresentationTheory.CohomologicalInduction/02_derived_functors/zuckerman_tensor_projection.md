---
id: classical_fpp.zuckerman_tensor_projection
title: Tensor projection formula for the derived Zuckerman functors
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_restriction_zuckerman
- classical_fpp.finite_pair_tensor_duality
- classical_fpp.pair_tensor_exactness
- classical_fpp.zuckerman_resolution_independence
- classical_fpp.zuckerman_compact_multiplicities
- classical_fpp.right_cohomological_induction
source:
  spans:
  - artifact: proof-classicalfpp-rightcohomologicaladjoint
    locator: line 50, ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInduction_adjointAction
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AdjointPairAction
  - ClassicalFPP.ZuckermanTensorProjection
  - ClassicalFPP.ZuckermanTensorReciprocity
  - ClassicalFPP.ZuckermanTensorHom
  - ClassicalFPP.ZuckermanDerivedTensorHom
  - ClassicalFPP.ZuckermanTensorCounit
  - ClassicalFPP.MapHomologyComposition
  - ClassicalFPP.HomologyComparisonComposition
  - ClassicalFPP.RightDerivedCoherence
  - ClassicalFPP.RightDerivedProjection
  - ClassicalFPP.AdjunctionProjection
  - ClassicalFPP.ZuckermanAdjointAction
  - ClassicalFPP.RightCohomologicalAdjoint
  declarations:
  - ClassicalFPP.Representations.adjointModule
  - ClassicalFPP.Representations.adjointActionNatTrans
  - ClassicalFPP.Representations.adjointActionCurried
  - ClassicalFPP.Representations.restrictCompactTensorIso
  - ClassicalFPP.Representations.zuckermanTensorDualIso
  - ClassicalFPP.Representations.zuckermanTensorDualIso_reciprocity
  - ClassicalFPP.Representations.zuckermanRestrictedTensorHomIso
  - ClassicalFPP.Representations.zuckermanTensorHomIso_square
  - ClassicalFPP.Representations.zuckermanDerivedTensorHomIso_square
  - ClassicalFPP.Representations.zuckermanRestrictedTensorExtIso
  - ClassicalFPP.Representations.zuckermanDerivedTensorExtIso_square
  - ClassicalFPP.Representations.zuckermanTensorDualIso_counit
  - ClassicalFPP.preservesHomology_comp
  - ClassicalFPP.mapHomologyIso_comp_hom
  - ClassicalFPP.homologyComparisonIso_comp
  - ClassicalFPP.RightDerived.projectionIso_hom_app_eq
  - ClassicalFPP.RightDerived.projectionIsoObj_comp
  - ClassicalFPP.RightDerived.projectionIsoObj_square
  - ClassicalFPP.Representations.zuckermanTensorDualResolution
  - ClassicalFPP.Representations.zuckermanDerivedTensorDualIsoObj
  - ClassicalFPP.Representations.zuckermanDerivedTensorDualIso
  - ClassicalFPP.RightDerived.projectionIsoObj_naturality
  - ClassicalFPP.rightAdjointProjection_transpose
  - ClassicalFPP.RightDerived.projectionIsoObj_app_compatibility
  - ClassicalFPP.Representations.restrictedAdjointAction
  - ClassicalFPP.Representations.restrictCompact_adjointAction
  - ClassicalFPP.Representations.zuckerman_adjointAction
  - ClassicalFPP.Representations.zuckermanDerived_adjointAction
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInduction_adjointAction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tensor projection formula for the derived Zuckerman functors

**Lemma.** Let $L\to K$ be a compact restriction with fixed complex Lie algebra $\mathfrak g$. Suppose that algebraic points separate both coordinate Hopf algebras and that both adjoint coactions preserve the Lie bracket. Let $\Gamma$ be the Zuckerman functor right adjoint to restriction $\operatorname{Res}$. If $T$ is a finite-dimensional $(\mathfrak g,K)$-module, $Y$ is a $(\mathfrak g,L)$-module and $j\geq 0$, then there is an isomorphism of $(\mathfrak g,K)$-modules
$$
 R^j\Gamma(Y)\otimes T^\vee \simeq
 R^j\Gamma\bigl(Y\otimes(\operatorname{Res} T)^\vee\bigr),
$$
where $T^\vee$ denotes the usual linear dual with the contragredient actions. The isomorphism is natural in $Y$.

**Proof.** The identity on the tensor product identifies restriction of the diagonal actions with the diagonal actions on the restricted tensor factors. Tensoring with $T$ is left adjoint to tensoring with $T^\vee$. Composing this adjunction with the restriction adjunction and identifying the two left adjoints gives the comparison of the ordinary functors. Tensoring with $(\operatorname{Res}T)^\vee$ preserves injective objects since its left adjoint preserves monomorphisms. Both tensor functors preserve homology. Apply the ordinary comparison to an injective resolution and take cohomology. A morphism between coefficient modules lifts to a morphism between their injective resolutions. Tensoring the lift gives a lift of the tensor product morphism, and the ordinary comparison commutes with these lifts. Taking cohomology gives the naturality assertion. $\square$

**Lemma.** Suppose that $A$ and $A\otimes T$ are projective in the larger pair category. On maps from $A\otimes T$ into $R^n\Gamma(Y)$, tensor transposition followed by the derived projection agrees, under the derived multiplicity comparison, with tensor transposition on the injective resolution. Under the identification of its cohomology with Ext, the resulting morphism has source $\operatorname{Ext}^n(\operatorname{Res}(A\otimes T),Y)$ and target $\operatorname{Ext}^n(\operatorname{Res} A,Y\otimes(\operatorname{Res}T)^\vee)$.

**Proof.** The ordinary projection intertwines the Hom bijections for the two composite adjunctions. Naturality in the coefficient module makes this equality an equality of cochain morphisms on an injective resolution. The canonical homology comparison for a composite of exact functors is the composite of their homology comparisons. Therefore the map on cohomology is the composite obtained from the existing derived projection and the derived multiplicity comparison. Applying the injective computation of Ext gives the stated morphism. $\square$

**Lemma.** Suppose that natural morphisms $X\otimes T\to X$ and $Y\otimes\operatorname{Res}T\to Y$ commute with compact restriction. Write $\mu_X$ and $\nu_Y$ for their transposes under the tensor adjunctions. The ordinary projection isomorphism $\eta_Y$ satisfies $\eta_Y\circ\mu_{\Gamma(Y)}=\Gamma(\nu_Y)$.

**Proof.** Apply the inverse Hom bijection for the composite of compact restriction and tensoring with $\operatorname{Res}T$. The left-hand side becomes the restricted evaluation followed by the Zuckerman counit. The right-hand side becomes the counit tensored with the identity on $\operatorname{Res}T$, followed by evaluation at $Y$. These morphisms are equal by naturality of the evaluation. $\square$

**Lemma.** Write $A$ and $B$ for tensoring by $T^\vee$ and $(\operatorname{Res}T)^\vee$, respectively, and write $\eta\colon A\Gamma\simeq\Gamma B$ for the ordinary comparison. Suppose that $\mu\colon\mathrm{id}\to A$ and $\nu\colon\mathrm{id}\to B$ are natural transformations with $\eta_Y\circ\mu_{\Gamma(Y)}=\Gamma(\nu_Y)$ for every $Y$. For the derived projection isomorphism $\eta^j$, one then has
$$
\eta^j_Y\circ\mu_{R^j\Gamma(Y)}=R^j\Gamma(\nu_Y)
\qquad (j\geq 0).
$$

**Proof.** The components of $\nu$ on an injective resolution of $Y$ form a cochain map lifting $\nu_Y$ to the resolution obtained by applying $B$. After applying $\Gamma$, the hypothesis identifies this cochain map with the composite through $\mu$ and the ordinary comparison in each degree. Since $A$ preserves homology, the cohomology map given by the cochain map induced by $\mu$ is the component of $\mu$ on cohomology under the canonical comparison. This gives the stated identity. $\square$

**Lemma.** Suppose that the rational adjoint coaction on $\mathfrak g$ preserves the bracket and differentiates to the adjoint Lie action. Then the Lie action on every algebraic pair module $X$ gives a natural morphism $X\otimes\mathfrak g\to X$, given by $v\otimes x\mapsto xv$. If $\mathfrak g$ is finite dimensional, it has the transpose $X\to X\otimes\mathfrak g^\vee$ under the tensor adjunction.

**Proof.** Lie equivariance is the identity $y(xv)=[y,x]v+x(yv)$. Rational equivariance follows from the covariance axiom of an algebraic pair module. Intertwining maps commute with the Lie action, and the tensor adjunction is natural. $\square$

**Lemma.** With $T=\mathfrak g$ in the adjoint representation, let $\mu_X$ and $\nu_Y$ denote the transposes of Lie algebra action for the larger and smaller pairs, respectively. For every degree $n$ and every coefficient module $Y$, the derived projection isomorphism carries $\mu_{R^n\Gamma(Y)}$ to $R^n\Gamma(\nu_Y)$.

**Proof.** The adjoint coaction of the smaller compact group is obtained by restriction from the larger group. Hence both evaluation maps send $v\otimes x$ to $xv$ and commute with the tensor comparison for compact restriction. The ordinary projection therefore carries $\mu_{\Gamma(Y)}$ to $\Gamma(\nu_Y)$. Apply the corresponding comparison for derived functors. In normalized right cohomological induction, take $Y$ to be the normalized parabolic coinduction of the inducing Levi module. $\square$

**Scope.** The action on the right derived functor is identified. The equivariance of the complementary exterior comparison on relative homology and cohomology is a further assertion. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
