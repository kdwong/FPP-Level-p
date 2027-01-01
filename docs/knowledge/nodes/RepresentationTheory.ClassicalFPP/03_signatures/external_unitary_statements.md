---
id: classical_fpp.external_unitary_statements
title: The propositions for the external unitary signature theorems
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_level_def
- classical_fpp.pair
source:
  spans:
  - artifact: classical-fpp-70
    locator: §3, pp. 6–20
lean:
  repository: fpp
  modules:
  - ClassicalFPP.UnitaryBlockData
  - ClassicalFPP.ExternalUnitarySignatures
  - ClassicalFPP.UnitaryMatrixCoordinates
  - ClassicalFPP.UnitaryBlockCharacters
  - ClassicalFPP.UnitaryBlockInduction
  declarations:
  - ClassicalFPP.UnitaryBlockDatum.lowestWeight
  - ClassicalFPP.UnitaryBlockDatum.IsValid
  - ClassicalFPP.UnitaryBlockDatum.HasGap
  - ClassicalFPP.UnitarySignatureContext
  - ClassicalFPP.UnitarySignatureContext.Theorem31Statement
  - ClassicalFPP.UnitarySignatureContext.Theorem32Statement
  - ClassicalFPP.UnitarySignatureContext.PrescribedExteriorBoundaryStatement
  - ClassicalFPP.UnitaryCompactCoordinates
  - ClassicalFPP.UnitaryCompactCoordinates.HasHighestWeight
  - ClassicalFPP.UnitaryMatrixCoordinates
  - ClassicalFPP.UnitaryMatrixCoordinates.HasMatrixInfinitesimalCharacter
  - ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
  - ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates.HasInducingCharacter
  - ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates.IsPrincipalSeries
  - ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates.IsCohomologicallyInduced
  - ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates.Selects
  - ClassicalFPP.UnitaryMatrixCoordinates.HasInducedBlockData
  - ClassicalFPP.UnitaryMatrixCoordinates.RealizesBlockData
  - ClassicalFPP.UnitaryMatrixCoordinates.IsStandard
  - ClassicalFPP.StandardUnitaryTheorem31Statement
  - ClassicalFPP.StandardUnitaryTheorem32Statement
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

**Statement.** A block datum specifies the sizes and orientation of each block, a half-integral content, ordered nonnegative paired exponents, and the positions of its coordinates in the two compact rows. Contents are ordered increasingly. The lowest weight is

```math
\mu=\gamma-\rho(\mathfrak u)+\varepsilon+2\rho(\mathfrak u\cap\mathfrak p),
```

where the parallelogram adjustment $\varepsilon$ is $1/2$ on one row and $-1/2$ on the other. A fundamental datum has successive content differences at most one. Its signed spectrum consists of $\gamma\pm x_i$ and the unmatched central coordinates. A gap $(\ell,h)$ has endpoints in this spectrum, width greater than one, and no spectral coordinate in its interior. For a block or subchain, avoidance of an ambient gap does not require either endpoint to belong to the local spectrum.

The full propositions specify the matrix interpretation of the real pair. Its compact coordinate algebra is identified with $\mathcal O(GL(p,\mathbb C))\otimes\mathcal O(GL(q,\mathbb C))$, and its complex Lie algebra with $\mathfrak{gl}(p+q,\mathbb C)$. Compact conjugation is $g\mapsto(g^{-1})^*$; Lie conjugation is $Y\mapsto-JY^*J$, where $J=\mathrm{diag}(1_p,-1_q)$. The compact inclusion and adjoint action are required to agree with the actual matrix coordinate functions.

A compact highest weight is specified by a nonzero vector fixed by both upper unipotent subgroups and transforming by the prescribed integral character of the diagonal torus. These weights exhaust the compact types. The tangent actions are $X\mapsto AXB^{-1}$ and $Y\mapsto BYA^{-1}$. The signed coordinate list retains all multiplicities. The block character is imposed through the actual center of the enveloping algebra and the nonzero highest vector of the Verma module of highest weight $\Lambda-\rho$.

**Definition of the attached constituent.** Let $\mathfrak q=\mathfrak l+\mathfrak u$ be the parabolic whose matrix entries satisfy $Y_{ij}=0$ whenever the content of the block containing $i$ is smaller than the content of the block containing $j$. Its Levi algebra consists of the block diagonal matrices. The compact Levi is specified by the quotient of the compact coordinate algebra by the off-block matrix entries. In each block choose an orthonormal maximally split basis: the matrix of the defining Hermitian form is antidiagonal, with the unmatched entry negative precisely for a block having one more negative coordinate. In this basis the upper triangular algebra $\mathfrak b_{\mathfrak l}$ is the complexification of a real minimal parabolic of the block Levi. Its compact Cartan subgroup is specified by the additional equations setting the off-diagonal entries in this basis equal to zero.

For a block of size $(r,s)$, put $m=\min(r,s)$ and $\gamma'=\gamma-\rho(\mathfrak u)$. The inducing line has differential

```math
\mathrm{diag}\bigl(\gamma'+\nu_1,\ldots,\gamma'+\nu_m,
\underbrace{\gamma'}_{\text{if }r\ne s},
\gamma'-\nu_m,\ldots,\gamma'-\nu_1\bigr)+\rho(\mathfrak b_{\mathfrak l}).
```

On the compact Cartan, its character has exponent $2\gamma'$ on each paired diagonal coordinate and exponent $\gamma'$ on an unmatched coordinate. The block-Levi principal series is the compact Zuckerman functor applied to coinduction from this line. Inflate the principal series to $\mathfrak q$, twist by $\det\mathfrak u$, coinduce to the ambient Lie algebra, and take the derived Zuckerman functor in degree $\dim(\mathfrak u\cap\mathfrak k)$. All these relations are defined through their adjunctions and the cohomology of injective resolutions. The designated irreducible module must be a subquotient of this actual induction and have the prescribed lowest compact type. Thus each split exponent remains attached to its original block before induction; the ambient central character alone is not used to identify the constituent.

**Statement of [Theorem 3.1](../../../paper/03.md#L10).** The proposition has four parts: a first-level witness for a fundamental gap; separate witnesses in the two directions for an isolated rectangle centered in the gap; the specified semi-spherical witness and its row interchange; and an isomorphism of the selected modules under parallelogram reversal exactly when every paired exponent is nonzero.

**Statement of [Theorem 3.2](../../../paper/03.md#L26).** The proposition gives the inward parallelogram witness under either strict exponent alternative, the interior-center witness on the block or an adjacent block centered in the gap, and the exterior witness on an interval extending toward larger contents. The last coordinate of the lowered row lies in the reaching block. The exterior assertion also permits prescribing the direction when the smaller-content boundary is strict in the lowered row. Each witness gives a negative vector in the full isotypic space and occurs in the appropriate tensor product with $\mathfrak p^+$ or $\mathfrak p^-$.

**Construction.**

1. Define the finite block data and their numerical weights. Identify the compact coordinate Hopf algebra, all complex points, the compact Lie inclusion, the adjoint action and the two real conjugations with their standard matrices.
2. Define highest weights by the diagonal and upper unipotent actions. Require the tangent representations to be the two off-diagonal matrix representations. Specify the compact Levi and split Cartan by their defining ideals, and retain the inducing character on each block. Attach the prescribed lowest type to a subquotient of the resulting actual cohomological induction, independently of every signature conclusion.
3. Quantify the two external propositions over data satisfying these standard conditions. The definitions of the standard data are independent of the two signature conclusions.

**Scope.** The [proofs of Theorems 3.1 and 3.2](../../../../../lean/ClassicalFPP/SectionThreeUnitary.lean) give the two stated propositions under the [external hypotheses on the standard realization](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/section-three-unitary.md). The inward comparison uses only the inward scalar at the outward zero. The prescribed exterior comparison uses the full compact isotypic space and a fixed tempered summand. The spectral-separation arguments apply the two conclusions as hypotheses. [Manuscript, pp. 7–8](../../../../../paper/FPP_Classical.pdf#page=7).
