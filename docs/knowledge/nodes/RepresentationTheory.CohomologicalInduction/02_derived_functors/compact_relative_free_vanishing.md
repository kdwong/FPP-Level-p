---
id: classical_fpp.compact_relative_free_vanishing
title: Compact relative vanishing for free nilradical coefficients
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_pair_cohomology
- classical_fpp.compact_relative_degree
- classical_fpp.compact_coinvariant_averaging
- classical_fpp.filtered_exactness
- classical_fpp.hermitian_dual_complexes
- classical_fpp.zuckerman_compact_multiplicities
- classical_fpp.relative_pair_coefficients
- classical_fpp.compact_hard_duality_terms
- classical_fpp.bernstein_compact_incoming
source:
  spans:
  - artifact: proof-classicalfpp-compactrelativefreecohomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactRelativeCohomology_isZero_of_free
  - artifact: proof-classicalfpp-oppositeinducedrelativevanishing
    locator: ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeZuckerman_isZero
  - artifact: proof-classicalfpp-compactrelativefreehomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactRelativeHomology_isZero_of_free
  - artifact: proof-classicalfpp-leftcohomologicalvanishing
    locator: ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction_isZero_above_degree
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactMixedCochainInvariants
  - ClassicalFPP.CompactFreeMixedCohomology
  - ClassicalFPP.OppositeInducedCompactTensor
  - ClassicalFPP.CompactParabolicLinearSplitting
  - ClassicalFPP.CompactRelativeMixedExtension
  - ClassicalFPP.CompactRelativeFreeVanishing
  - ClassicalFPP.CompactRelativeFreeCohomology
  - ClassicalFPP.CompactFiniteHom
  - ClassicalFPP.OppositeInducedRelativeVanishing
  - ClassicalFPP.CompactRelativeFreeHomology
  - ClassicalFPP.LeftCohomologicalVanishing
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.compactMixedLieCochain_differential_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactMixed_cochains_exact_of_free
  - ClassicalFPP.ProperThetaStableParabolic.compactMixed_invariant_primitive_of_free
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeCompactTensor_free
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeCompactMultiplicityCoefficient_free
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalSectionProjection_properties
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactRelativeCochain_mixed_extension
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochain_mixed_invariant
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochain_mixed_closed
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochain_correct_of_free
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochain_next_of_zero_nilradical_degree
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochains_exact_of_free
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCochain_zero_injective_of_free
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeCohomology_isZero_of_free
  - ClassicalFPP.Representations.isZero_of_finiteCompactHom
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeCompactMultiplicity_isZero
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeCompactZuckerman_isZero
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeZuckerman_isZero
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviRelativeHomologyIsoCohomologyUntwistedAt
  - ClassicalFPP.ProperThetaStableParabolic.compactRelativeHomology_isZero_of_free
  - ClassicalFPP.ProperThetaStableParabolic.leftCohomologicalInduction_isZero_above_degree
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact relative vanishing for free nilradical coefficients

**Theorem.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be the specified algebraic $\theta$-stable parabolic. Put $\mathfrak u_c=\mathfrak u\cap\mathfrak k$ and $S=\dim_{\mathbb C}\mathfrak u_c$. Let $K$ be the ambient compact group and let $L_c$ be the compact Levi subgroup, with differentiated Lie algebra $\mathfrak l_c$. Assume that the complex points of both groups separate their coordinate Hopf algebras and that the coordinate algebra of $L_c$ admits a left integral taking the value $1$ at the identity. If $Y$ is an algebraic $(\mathfrak k,L_c)$-module free over $U(\mathfrak u_c)$ for its restricted Lie action, then
```math
H^j(\mathfrak k,L_c;Y)=0\qquad(0\le j<S).
```
The standing algebraic compact hypotheses identify the differentiated compact Levi with $\mathfrak l\cap\mathfrak k$.

**Proof.** Put $\mathfrak q_c=\mathfrak q\cap\mathfrak k$. In degree $j$, let $F^p$ consist of relative cochains vanishing on every tuple with fewer than $p$ entries outside $\mathfrak q_c$. The coboundary preserves this filtration, $F^0=C^j$, and $F^{j+1}=0$. Mixed restriction identifies the differential of a component of transverse degree $p$ with the ordinary $\mathfrak u_c$-differential on
```math
\mathrm{Hom}_{\mathbb C}\!\left(\bigwedge^p(\mathfrak k/\mathfrak q_c),Y\right).
```
Its kernel on $F^p$ is $F^{p+1}$. The compact nilradical adjoint operators have trace zero. Freeness and the tensor identity give ordinary nilradical cohomology vanishing below $S$. Averaging a primitive with the normalized integral makes the primitive $L_c$-invariant. The complementary projections and averaging then extend it to an invariant horizontal cochain, hence to an actual relative cochain. Subtracting its coboundary carries the original cocycle into $F^{p+1}$. When the nilradical degree is zero, injectivity of the ordinary degree-zero differential gives the same conclusion without subtraction. The finite descending filtration criterion therefore gives exactness in every positive degree below $S$. The degree-zero argument gives injectivity of the first relative differential when $S>0$. This proves the assertion. $\square$

**Proposition.** Let $M$ be normalized opposite enveloping induction, let $T$ be any finite-dimensional algebraic compact representation, and let $T_{L_c}$ denote its restriction to $L_c$. The coefficient $M|_{\mathfrak k}\otimes T_{L_c}^{\vee}$ is free over $U(\mathfrak u_c)$, and the preceding vanishing applies to this coefficient.

**Proof.** Normalized opposite induction is free over $U(\mathfrak u_c)$. The tensor identity preserves freeness for the diagonal action when tensoring with any $(\mathfrak k,L_c)$-module. Apply this to the contragredient of $T_{L_c}$. $\square$

**Proposition.** Suppose in addition that the coordinate Hopf algebra of $K$ is linearly reductive. For every normalized opposite enveloping induction $M$,
```math
R^j\Gamma(M)=0\qquad(0\le j<S),
```
where $\Gamma$ denotes algebraic Zuckerman induction from the compact Levi to $K$ with the ambient Lie action retained.

**Proof.** The compact multiplicity comparison computes every finite-dimensional compact multiplicity of $R^j\Gamma(M)$ by the relative cohomology with coefficient $M|_{\mathfrak k}\otimes T_{L_c}^{\vee}$. The preceding proposition makes each multiplicity zero. Every vector in a rational compact representation belongs to a finite-dimensional rational subrepresentation. Since the compact Lie action is the differentiated compact action, these finite-dimensional sources detect the zero compact module. Restriction to the compact Lie algebra retains the underlying vector space, so the original derived module is zero as well. $\square$

**Proposition.** Suppose that the coordinate Hopf algebras of $K$ and $L_c$ decompose as direct sums of finite-dimensional subcoalgebras, with $\mathbb C1$ a summand in each decomposition. Then normalized left cohomological induction vanishes in every degree $j>S$.

**Proof.** The compact relative quotient has dimension $2S$, and its dual determinant line is trivial. Choosing a scalar identification of this line gives untwisted duality between relative homology in degree $j$ and relative cohomology in degree $2S-j$ for $j\le 2S$. Freeness gives vanishing when $S<j\le2S$. In degrees $j>2S$, the relative chain term is zero. Apply these assertions to every finite compact multiplicity coefficient and use the Bernstein multiplicity comparison. Finite compact sources detect zero as in the preceding proof. $\square$

**Relation to [Theorem 2.3](../../../paper/02.md#L35).** These are prerequisites for comparing the induced Hermitian forms on the actual bottom-layer image. They do not identify the selected irreducible constituent or prove the asserted signature inclusion.
