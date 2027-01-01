---
id: classical_fpp.type_a_functoriality
title: Functoriality of the normalized general linear compact realization
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.type_a_common_haar
- classical_fpp.type_a_evaluation
- classical_fpp.parameter_affine
source:
  spans:
  - artifact: proof-classicalfpp-typeatwoblockactionfamily
    locator: line 262, ClassicalFPP.MatrixNormalization.typeATwoBlockActionFamily_intertwines
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactInductionMaps
  - ClassicalFPP.TypeATwoBlockActionFamily
  declarations:
  - ClassicalFPP.CompactSections.compactInducedMap
  - ClassicalFPP.CompactSections.compactInducedMap_apply
  - ClassicalFPP.CompactSections.compactInducedMap_id
  - ClassicalFPP.CompactSections.compactInducedMap_comp
  - ClassicalFPP.CompactSections.compactInducedMap_injective
  - ClassicalFPP.CompactSections.compactInducedMap_pairing
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactPart
  - ClassicalFPP.MatrixNormalization.typeATwoBlockInducingAction
  - ClassicalFPP.MatrixNormalization.TypeATwoBlockActionFamily
  - ClassicalFPP.MatrixNormalization.typeATwoBlock_tangentSum_surjective
  - ClassicalFPP.MatrixNormalization.typeATwoBlockActionFamily
  - ClassicalFPP.MatrixNormalization.TypeATwoBlockActionFamily.action_unique
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactMap
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactMap_apply
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactMap_id
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactMap_comp
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactMap_injective
  - ClassicalFPP.MatrixNormalization.typeATwoBlockCompactMap_surjective
  - ClassicalFPP.MatrixNormalization.TypeATwoBlockActionFamily.intertwines
  - ClassicalFPP.MatrixNormalization.typeATwoBlockActionFamily_intertwines
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Functoriality of the normalized general linear compact realization

**Theorem.** Let $A,D$ be finite ordered sets and fix $j\in A\sqcup D$. Put $G=\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$, let $P$ preserve $\mathbb R^A$, let $L$ be its block-diagonal Levi subgroup, and put $K=\mathrm O(\mathbb R^A\oplus\mathbb R^D)$, $C=P\cap K$, and $M=L\cap K$. Identify $C$ with $M$ by the identity on ambient matrices. Either block may be empty. Write $\mathfrak g,\mathfrak p,\mathfrak l,\mathfrak k$ for the real Lie algebras of these groups and $p:P\to L$ for the Levi retraction.

For a Harish-Chandra $(\mathfrak l_{\mathbb C},M)$-module $(V,\sigma,\rho)$, let $S(V)$ be the sum of the finite-dimensional smooth right-translation invariant subspaces of
```math
\{f:K\to V:f(cx)=\rho(c)f(x)\text{ for all }c\in C,\ x\in K\}.
```
Denote right translation on $S(V)$ by $\pi_V$. For $\nu\in\mathrm{Hom}_{\mathbb R}(\mathbb R^2,\mathbb C)$, put
```math
\ell(g)=(\log|\det g_{AA}|,\log|\det g_{DD}|),\qquad
\chi_\nu(g)=\Delta_P(g)^{1/2}\exp(\nu(\ell(g))),
```
```math
\delta_{V,\nu}(Y)=\sigma(dp(Y))+d\chi_\nu(Y)\,\mathrm{id}_V
\quad(Y\in\mathfrak p).
```
Here $(R_g)_*\mu_P=\Delta_P(g)\mu_P$ for a left Haar measure $\mu_P$ on $P$, with $R_g(h)=hg$.

There is a unique family of complex Lie algebra actions $\alpha_{V,\nu}:\mathfrak g_{\mathbb C}\to\mathrm{End}_{\mathbb C}S(V)$ satisfying, for every $k\in K$, $X\in\mathfrak g_{\mathbb C}$, $Z\in\mathfrak k$, $Y\in\mathfrak p$, and $f\in S(V)$,
```math
\pi_V(k)\alpha_{V,\nu}(X)f
=\alpha_{V,\nu}(\mathrm{Ad}(k)X)\pi_V(k)f,
```
```math
\alpha_{V,\nu}(d_KZ)=d\pi_V(Z),\qquad
(\alpha_{V,\nu}(d_PY)f)(1)=\delta_{V,\nu}(Y)f(1).
```
The maps $d_P,d_K$ are the differentials of the original inclusions; real vectors are included in their complexifications. These actions satisfy
```math
\alpha_{V,\nu+z\eta}(X)=\alpha_{V,\nu}(X)
+z\bigl(\alpha_{V,\nu+\eta}(X)-\alpha_{V,\nu}(X)\bigr)
```
for every $\nu,\eta$, $z\in\mathbb C$, and $X\in\mathfrak g_{\mathbb C}$. Their construction requires no Hermitian form.

Let $(W,\zeta,\tau)$ be another such module. A complex linear map $T:V\to W$ commuting with the $M$-actions induces
```math
I(T):S(V)\longrightarrow S(W),\qquad (I(T)f)(k)=T(f(k)).
```
The assignment $T\mapsto I(T)$ is linear and injective, preserves identities and compositions, and preserves surjectivity. If $T\sigma(X)=\zeta(X)T$ for every $X\in\mathfrak l_{\mathbb C}$, then, for every $\nu$ and $X\in\mathfrak g_{\mathbb C}$,
```math
I(T)\alpha_{V,\nu}(X)=\alpha_{W,\nu}(X)I(T).
```
Thus the same pointwise map intertwines all normalized parameter actions. If sesquilinear forms $b_V,b_W$ satisfy $b_W(Tv,Tw)=b_V(v,w)$, then their integral forms, whenever given by the same measure on $K$, satisfy $H_W(I(T)f,I(T)h)=H_V(f,h)$.

**Proof.** The original parabolic and orthogonal tangent inclusions satisfy $\mathfrak g=d_P\mathfrak p+d_K\mathfrak k$. The existing affine action-existence theorem therefore applies to the actual Levi retraction, compact inclusions, and block logarithm. It supplies the stated family and affine identity without using a Hermitian form.

Pointwise application of $T$ preserves equivariance and finite-dimensional smooth translation spaces. The identity, composition, and linearity assertions follow pointwise. Evaluation at $1$ is surjective by the [evaluation theorem](type_a_evaluation.md); equality of two induced maps therefore implies equality of the coefficient maps. Preservation of surjectivity follows from the existing exactness theorem for smooth locally finite compact coinduction.

If $T$ also intertwines the Levi Lie algebra actions, then $T\delta_{V,\nu}(Y)=\delta_{W,\nu}(Y)T$ for every $Y\in\mathfrak p$, since the character contribution is scalar. Naturality of the compact differential and the two parabolic evaluation identities give the desired ambient intertwining identity at $1$ on both tangent images. Their spanning property and compact covariance give the identity at every point of $K$. This argument applies to any two action families satisfying the three defining identities; taking $T=\mathrm{id}_V$ proves uniqueness. Finally, the equality of integral forms follows by integrating the pointwise equality of their integrands. $\square$

**Scope.** This theorem concerns the original two-block real general linear parabolic, its full orthogonal compact group, and arbitrary Levi Harish-Chandra modules. The [smooth locally finite coinduction theorem](../../RepresentationTheory.CohomologicalInduction/00_prerequisites/compact_transitivity.md) supplies the isomorphism of the underlying iterated compact realizations. The [normalizing character identities](../../RepresentationTheory.CohomologicalInduction/00_prerequisites/nested_block_characters.md) are proved for actual nested parabolics. The [original nested Lie groups and compact intersections](../../RepresentationTheory.CohomologicalInduction/00_prerequisites/nested_block_lie_groups.md) now have their smooth matrix and block identifications. Finite generation of the induced actions, compatibility of normalized ambient actions with induction in stages, rational compact comparisons, comparisons with classified standard modules, and Weyl-conjugate target identifications remain outstanding. No assertion about survival in the selected irreducible image or its first noncompact level is added. The two authorized external assumptions are unchanged.
