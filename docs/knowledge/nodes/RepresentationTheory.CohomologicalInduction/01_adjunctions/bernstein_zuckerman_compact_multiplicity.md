---
id: classical_fpp.bernstein_zuckerman_compact_multiplicity
title: Middle-degree Bernstein and Zuckerman compact multiplicities
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_lie_bernstein
- classical_fpp.compact_lie_zuckerman
- classical_fpp.compact_hard_duality_terms
- classical_fpp.relative_pair_coinvariant_complex
- classical_fpp.zuckerman_compact_multiplicities
- classical_fpp.rational_pair_subquotients
- classical_fpp.lie_restriction_induction
- classical_fpp.bernstein_adjoint_projection
- classical_fpp.bernstein_compact_incoming
source:
  spans:
  - artifact: proof-classicalfpp-bernsteinzuckermanambientcomparison
    locator: line 281, ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_ambientNatIso
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BernsteinZuckermanAmbientComparison
  - ClassicalFPP.BernsteinZuckermanCompactMultiplicity
  - ClassicalFPP.CompactFiniteHom
  - ClassicalFPP.CompactAdjointNaturality
  - ClassicalFPP.CohomologicalCompactAdjointTransport
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactHomIso_adjointAction
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_ambientNatIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactHomIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactHomIso_precomp
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_compactIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactHomIso_naturality
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactIso_hom_comp
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactNatIso
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactCoefficient_restriction
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactCoefficient_bottomLayer
  - ClassicalFPP.Representations.exists_compactIso_of_finiteHomIso
  - ClassicalFPP.Representations.compactHom_adjointAction_apply
  - ClassicalFPP.Representations.exists_ambientIso_of_compactHom_adjointAction
  - ClassicalFPP.Representations.exists_ambientNatIso_of_compactHom_adjointAction
  - ClassicalFPP.Representations.compactHomAdjointAction
  - ClassicalFPP.Representations.compactHomAdjointAction_app
  - ClassicalFPP.Representations.compactHomAdjointAction_transpose
  - ClassicalFPP.Representations.compactHomAdjointAction_transport
  - ClassicalFPP.ProperThetaStableParabolic.cohomologicalCompactAdjointCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinCompactLie_adjointAction
  - ClassicalFPP.ProperThetaStableParabolic.zuckermanCompactLie_adjointAction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Middle-degree Bernstein and Zuckerman compact multiplicities

**Theorem.** Fix a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$. Let $K$ and $M\subset K$ denote the complexified maximal compact group and compact Levi subgroup, with Lie algebras $\mathfrak k$ and $\mathfrak m$. For $H=K,M$ assume that the complex points separate $\mathcal O(H)$ and that
```math
\mathcal O(H)=\bigoplus_{i\in I_H}D_i,\qquad
\dim_{\mathbb C}D_i<\infty,\qquad D_{i_0}=\mathbb C\,1
```
for subcoalgebras $D_i$. Set $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$, $W=\mathfrak k/\mathfrak m$, $d=\dim_{\mathbb C}W$, and fix a linear isomorphism $\varepsilon:(\bigwedge^d W)^*\xrightarrow{\sim}\mathbb C$. Let $P_M^K$ and $\Gamma_M^K$ be the left and right adjoints of restriction of algebraic pair modules from $(\mathfrak g,K)$ to $(\mathfrak g,M)$. There exists a natural isomorphism of functors from algebraic $(\mathfrak g,M)$-modules to algebraic $(\mathfrak g,K)$-modules
```math
E^\varepsilon:L_S P_M^K\xrightarrow{\ \sim\ }R^S\Gamma_M^K .
```
For each morphism $f:X\to Y$ of $(\mathfrak g,M)$-modules,
```math
(R^S\Gamma_M^K)(f)\circ E_X^\varepsilon
=E_Y^\varepsilon\circ(L_S P_M^K)(f).
```
The restriction of $E_X^\varepsilon$ to $(\mathfrak k,K)$ is the compact relative duality comparison for $\varepsilon$.

**Proof.** Compact relative duality for $\varepsilon$ identifies degree-$S$ homology and cohomology on $X|_{\mathfrak k}\otimes(T|_M)^*$, hence the Bernstein and Zuckerman multiplicities of $T$. For a finite-dimensional compact module $T$, the morphism $f:T\to X|_{\mathfrak k}$ determines the morphism $T\otimes\mathfrak g\to X|_{\mathfrak k}$ given by $t\otimes x\mapsto x f(t)$. By the tensor comparison for Bernstein and Zuckerman induction, both evaluations pass to the same morphism of relative coefficients. Naturality of the middle-degree relative duality gives commutativity with that morphism. Hence the compact comparison carries the two evaluations into one another. Taking $f$ to be the inclusion of a finite-dimensional compact submodule tests the Lie action on every vector. The resulting ambient isomorphisms are natural by the naturality of the compact comparison. $\square$

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a $\theta$-stable parabolic with compact Levi group $M$ in $K$. Assume the algebraic point separation and coalgebra decompositions of the compact relative duality. Set $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$ and fix a linear identification of the compact relative dual determinant line with $\mathbb C$. Let $P_K$ and $\Gamma_K$ denote Bernstein induction and Zuckerman induction from $(\mathfrak g,M)$ to $(\mathfrak g,K)$, respectively. For each algebraic $(\mathfrak g,M)$-module $X$ and each finite-dimensional algebraic $(\mathfrak k,K)$-module $T$, there is an isomorphism
```math
\mathrm{Hom}_{(\mathfrak k,K)}(T,(L_S P_K X)|_{\mathfrak k})
\ \cong
\ \mathrm{Hom}_{(\mathfrak k,K)}(T,(R^S\Gamma_K X)|_{\mathfrak k}).
```

The comparison is natural in $T$ and in morphisms of the ambient coefficient module $X$, and is induced by a natural isomorphism of algebraic $(\mathfrak k,K)$-modules
$
(L_S P_K X)|_{\mathfrak k}\ \cong\ (R^S\Gamma_K X)|_{\mathfrak k}.
$

**Proof.** Both derived functors commute with restriction of the Lie algebra to $\mathfrak k$ in the indicated algebraic pairs. The left multiplicity space is relative homology in degree $S$ with coefficients $X|_{\mathfrak k}\otimes(T|_M)^*$. The right multiplicity space is relative cohomology in degree $S$ with the same coefficients. Apply untwisted compact relative duality in degree $S$. The two multiplicity calculations and relative duality commute with the maps on coefficients obtained by taking the dual of a map of compact types. Thus the composite is natural under precomposition.

Every vector of a rational compact module belongs to a finite-dimensional rational submodule. The compact Lie algebra acts on such a submodule by differentiation, so the inclusion is a morphism of $(\mathfrak k,K)$-modules. Apply the comparison to these inclusions. Naturality gives agreement on overlaps by passing to the sum of any two finite-dimensional submodules. The resulting map is linear and colinear because its restriction to each of these submodules has both properties. The inverse comparisons give the inverse morphism. Factoring any map from a finite-dimensional module through its image shows that the resulting isomorphism induces the prescribed comparison on every multiplicity space. $\square$

**Proposition.** The middle-degree comparison is defined for every algebraic $(\mathfrak k,M)$-module. For a coefficient restricted from $(\mathfrak g,M)$, this comparison agrees with the preceding isomorphism for the same identification of the relative determinant line. Applied to the compactly generated submodule of normalized opposite induction, it carries the derived Bernstein inclusion followed by the normalized comparison to the right bottom-layer map.

**Proof.** Apply compact relative duality directly to the multiplicities of the compact Lie coefficient and use the same reconstruction from finite-dimensional compact submodules. The Bernstein and Zuckerman restriction isomorphisms transport these multiplicities to those of the restricted ambient coefficient. The two comparisons agree on every finite-dimensional compact submodule by construction. Naturality for the compactly generated inclusion and for the normalized map from opposite induction to coinduction gives the claimed identity of bottom-layer morphisms. $\square$
