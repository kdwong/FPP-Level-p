---
id: classical_fpp.compact_hard_duality_terms
title: Compact relative homology–cohomology duality
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_density
- classical_fpp.complementary_exterior_duality
- classical_fpp.compact_relative_exterior_coordinates
- classical_fpp.compact_relative_chain_complex
- classical_fpp.rational_exterior_duality
- classical_fpp.relative_pair_cohomology
- classical_fpp.compact_hecke_integral
- classical_fpp.compact_relative_degree
- classical_fpp.compact_levi_determinant
- classical_fpp.cartan_compact_trace
source:
  spans:
  - artifact: proof-classicalfpp-compactleviuntwistedduality
    locator: line 96, ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDuality_inv_naturality
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHardDualityTerm
  - ClassicalFPP.CompactRelativeDualDeterminant
  - ClassicalFPP.CompactRelativeDualityTerm
  - ClassicalFPP.CompactRelativeDualityDifferential
  - ClassicalFPP.CompactRelativeBoundedDegrees
  - ClassicalFPP.CompactRelativeTangentTrace
  - ClassicalFPP.FullPairCoordinatesUnimodular
  - ClassicalFPP.CompactRelativeQuotientTrace
  - ClassicalFPP.ComplementaryHomology
  - ClassicalFPP.CompactRelativeCoefficientChainMap
  - ClassicalFPP.CompactPairExterior
  - ClassicalFPP.CompactPairExteriorNaturality
  - ClassicalFPP.CompactDeterminantNaturality
  - ClassicalFPP.CompactRelativeCoefficientFunctor
  - ClassicalFPP.RelativePairCoefficientCochainMap
  - ClassicalFPP.CompactRelativeHomologyDuality
  - ClassicalFPP.CompactRelativeTermNaturality
  - ClassicalFPP.CompactRelativeDualityNaturality
  - ClassicalFPP.CompactLeviRelativeHomologyDuality
  - ClassicalFPP.CompactLeviUntwistedDuality
  declarations:
  - ClassicalFPP.CompactHecke.compactHardDualityTerm
  - ClassicalFPP.CompactHecke.compactHardDualityTerm_eval
  - ClassicalFPP.LieCochain.compactRelativeDualDeterminant
  - ClassicalFPP.LieCochain.compactRelativeDualDeterminant_projectedAction
  - ClassicalFPP.LieCochain.compactRelativeDualityTerm
  - ClassicalFPP.LieCochain.compactRelativeDuality_d
  - ClassicalFPP.LieCochain.compactPairRelativeChain_isZero
  - ClassicalFPP.LieCochain.relativePairCochain_isZero
  - ClassicalFPP.LieCochain.relativePairCochain_finite
  - ClassicalFPP.LieCochain.trace_quotientAdjoint_add
  - ClassicalFPP.GKCoordinates.trace_ad_eq_zero_of_normalizedIntegral
  - ClassicalFPP.LieCochain.trace_quotientAdjoint_eq_zero_of_normalizedIntegral
  - ClassicalFPP.complementaryHomologyIso
  - ClassicalFPP.complementaryHomologyIso_inv_naturality
  - ClassicalFPP.LieCochain.compactRelativeCoefficientChainMap
  - ClassicalFPP.LieCochain.compactPairRelativeCoefficientChainMap
  - ClassicalFPP.LieCochain.compactPairExteriorEquiv_naturality
  - ClassicalFPP.LieCochain.compactDeterminantCochainEquiv_natural_mkQ
  - ClassicalFPP.LieCochain.compactDeterminantCochainEquiv_natural
  - ClassicalFPP.LieCochain.compactPairRelativeCoefficientFunctor
  - ClassicalFPP.LieCochain.relativePairCoefficientCochainMap
  - ClassicalFPP.LieCochain.compactRelativeHomologyIsoCohomology
  - ClassicalFPP.LieCochain.compactRelativeDualityTerm_natural
  - ClassicalFPP.LieCochain.compactRelativeHomologyIsoCohomology_inv_naturality
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviRelativeHomologyIsoCohomology
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviDeterminantLine_nonempty_scalarEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviRelativeHomologyIsoCohomologyUntwisted
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviDeterminantUntwist_hom_naturality
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDuality_inv_naturality
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact relative homology–cohomology duality

**Statement.** Let $C$ be a commutative complex Hopf algebra with a direct sum decomposition into finite-dimensional subcoalgebras, including $\mathbb C1$. Let $\mathcal H(C)$ be its finite-support convolution algebra and let $\mathcal D:C\to\mathcal H(C)$ be the isomorphism defined by the normalized integral. Let $W$ be a complex vector space of dimension $m=j+k$, let $D=\bigwedge^m W$, and let $U$ be any complex vector space. There is a linear isomorphism
```math
\mathcal H(C)\otimes\left((\bigwedge^jW\otimes D^*)\otimes U\right)
\xrightarrow{\sim} C\otimes\mathrm{Hom}_{\mathbb C}(\bigwedge^k W,U).
```
For $a\in C$, $x\in\bigwedge^jW$, $\omega\in D^*$ and $v\in U$, contract the coordinate factor of the image of $\mathcal D(a)\otimes((x\otimes\omega)\otimes v)$ by $f\circ\mathscr S$, where $f\in C^*$ and $\mathscr S$ is the antipode. The resulting map is
```math
y\longmapsto f(\mathscr S(a))\,\omega(x\wedge y)\,v.
```

Let $(\mathfrak m,M)\subseteq(\mathfrak k,M)$ be compatible algebraic pairs with finite-dimensional Lie algebras and with a surjective tangent map onto $\mathfrak m$. Suppose that the complex points of $M$ separate its coordinate Hopf algebra, and that this Hopf algebra decomposes into finite-dimensional subcoalgebras including $\mathbb C1$. Put $W=\mathfrak k/\mathfrak m$, $m=\dim_{\mathbb C}W$, and $D_W=\bigwedge^m W$. Assume that the action of each element of $\mathfrak m$ on $W$ has trace zero. The rational dual determinant module $D_W^*$ then extends to $(\mathfrak k,M)$ with zero Lie algebra action. For each coefficient module $V$ and $j+k=m$, complementary contraction identifies the compact relative chain term for $D_W^*\otimes V$ in degree $j$ with the relative cochain term for $V$ in degree $k$.

If the ambient adjoint action on $\mathfrak k$ has trace zero, then the tangent action on $W$ has trace zero. Indeed, for $x\in\mathfrak m$ the traces on $\mathfrak m$ and $W$ add to the trace on $\mathfrak k$, and the normalized integral implies that $\mathrm{ad}_{\mathfrak m}(x)$ has trace zero.

Let a rationally equivariant linear section of $\mathfrak k\to W$ give a projected bracket with zero adjoint trace. For the actual relative boundary $\partial$ and coboundary $d$, the complementary term isomorphisms satisfy $e_{j-1}\partial=(-1)^j d e_j$. The relative complexes vanish in degrees greater than $m$.

For vector space complexes concentrated in degrees $0$ through $m$, complementary isomorphisms of the terms that satisfy $e_{j-1}\partial=(-1)^j d e_j$ induce isomorphisms between homology in degree $j$ and cohomology in degree $m-j$, including the endpoints.

A morphism of coefficients induces a map of the relative compact chain complexes and a map of the relative cochain complexes. The chain map is induced by applying the coefficient morphism to an absolute representative, and it commutes with the passage to quotient exterior coordinates. The cochain map is postcomposition with the coefficient morphism. Complementary contraction on averaged exterior representatives commutes with the coefficient morphism. Thus the complementary term isomorphisms form a commutative square. This square induces the naturality of the determinant-twisted duality on homology and cohomology.

Consequently, if the ambient adjoint action on $\mathfrak k$ has trace zero, then for every coefficient module $V$ and every $0\leq j\leq m$, complementary contraction gives an isomorphism from the compact relative homology in degree $j$ with coefficient $D_W^*\otimes V$ to the relative cohomology in degree $m-j$ with coefficient $V$.

For the actual compact Levi of the parabolic, the adjoint action on $\mathfrak k$ has trace zero and $m=2S$. The preceding duality therefore compares relative homology and cohomology in degree $S$. The dual determinant line is a trivial one-dimensional module. A linear identification of this line with $\mathbb C$ gives the isomorphism in degree $S$ with the original coefficient $V$ on both sides. For a fixed identification, untwisting commutes with every coefficient morphism, since on a pure tensor it acts by multiplying the coefficient by the scalar image of the determinant factor. Together with the naturality of complementary contraction, this proves naturality of the untwisted isomorphism on homology and cohomology.

**Proof plan.**

1. Apply $\mathcal D^{-1}$ in the first factor and exterior multiplication followed by evaluation in the other factors.
2. On the displayed elementary tensor the first factor becomes $a$. Evaluation of that factor by $f\circ\mathscr S$ and of the exterior factors by $\omega$ gives the formula.
3. The infinitesimal action on $D_W$ is the trace. Its vanishing on $\mathfrak m$ gives zero differential for the dual determinant coaction and hence allows the zero Lie algebra action on the extension. In the projected quotient coordinates, whenever the projected bracket has zero trace, the coefficient action on $D_W^*\otimes V$ agrees with the coefficient action twisted by the negative trace appearing in complementary contraction.
4. Pass to exterior quotient coordinates on compact relative chains. Normalized averaging and exterior contraction identify coinvariants of the exterior tensor with equivariant maps from the complementary exterior power. Pull those equivariant maps back along the Lie algebra quotient to obtain relative cochains.
5. The trace is additive for an invariant subspace and its quotient. For the compact tangent Lie algebra, the commutator subspace is stable under the rational adjoint action. Averaging a section of its quotient gives a complementary subspace preserved by the tangent action. The complement is central since every bracket lies in the commutator subspace. Trace vanishes on both the commutator subspace and the central complement.
6. Express the actual differentials in the section. The signed exterior contraction identity compares the projected boundary and coboundary. Evaluation on lifted arguments determines a relative cochain, so the identity holds on the actual complexes. Both terms vanish above $m$ because the corresponding exterior powers of $W$ vanish.
7. In adjacent degrees the signs can be absorbed into the term isomorphisms. In the comparison from the cochain short complex to the chain short complex, the first map at the lower cochain endpoint is an epimorphism to a zero term and the third map at the lower chain endpoint is a monomorphism from a zero term. Since the middle map is an isomorphism, the comparison induces an isomorphism on homology in all complementary degrees.
8. For an ambient adjoint action of trace zero, choose a rationally equivariant section by normalized averaging. The trace of its projected bracket equals the ambient adjoint trace on lifted vectors, hence the projected bracket has trace zero. Apply the signed identity and the degree bounds to obtain the asserted compact relative duality. For the compact Lie algebra of the Cartan pair, use its adjoint trace vanishing and the dimension formula for the actual compact Levi tangent quotient. $\square$

**Scope.** The compact relative duality gives the comparison on homology in all complementary degrees. If the coefficient has finite compact multiplicities, every relative cochain term is finite-dimensional, since it is the space of equivariant maps from a finite-dimensional exterior power. Compatibility with the full ambient Lie algebra action remains open in general complementary degrees. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
