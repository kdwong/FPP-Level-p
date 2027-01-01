---
id: classical_fpp.type_a_evaluation
title: Evaluation and Hermitian signs in general linear compact induction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.type_a_common_haar
source:
  spans:
  - artifact: proof-classicalfpp-typeatwoblockevaluation
    locator: line 92, ClassicalFPP.MatrixNormalization.typeATwoBlock_Haar_detects_signs
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactInductionEvaluation
  - ClassicalFPP.MatrixCompactPeak
  - ClassicalFPP.TypeATwoBlockEvaluation
  declarations:
  - ClassicalFPP.CompactSections.exists_compactInduced_eval_ne_zero
  - ClassicalFPP.CompactSections.compactInduced_evaluation_surjective
  - ClassicalFPP.MatrixNormalization.realMatrixComplexRepresentation
  - ClassicalFPP.MatrixNormalization.realMatrixComplexRepresentation_injective
  - ClassicalFPP.MatrixNormalization.isSmoothFinite_realMatrixComplexRepresentation
  - ClassicalFPP.MatrixNormalization.exists_orthogonalCompactScalar_peak
  - ClassicalFPP.MatrixNormalization.typeATwoBlock_evaluation_surjective
  - ClassicalFPP.MatrixNormalization.nontrivial_typeATwoBlockCompactInduction
  - ClassicalFPP.MatrixNormalization.typeATwoBlock_Haar_detects_signs
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation and Hermitian signs in general linear compact induction

**Theorem.** Let $A,D$ be finite ordered sets and fix $j\in A\sqcup D$. Put $G=\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$, let $P$ preserve $\mathbb R^A$, let $L$ be its block-diagonal Levi subgroup, and put $K=\mathrm O(\mathbb R^A\oplus\mathbb R^D)$, $C=P\cap K$, and $M=L\cap K$. Identify $C$ with $M$ by the identity on ambient matrices. Either block may be empty.

Let $\rho$ be a complex representation of $M$ on a vector space $V$ such that every vector belongs to a finite-dimensional invariant subspace with smooth orbit maps. No topology on $V$ is required. Let $S$ be the sum of the finite-dimensional subspaces of
```math
\{f:K\to V:f(cx)=\rho(c)f(x)\text{ for every }c\in C,\ x\in K\}
```
that are stable under right translation and on which right translation has smooth orbit maps. Then evaluation
```math
\mathrm{ev}_1:S\longrightarrow V,\qquad f\longmapsto f(1)
```
is surjective. In particular, $V\ne0$ implies $S\ne0$.

Let $b$ be an $M$-invariant Hermitian form on $V$, and let $H$ be its compact Haar form,
```math
H(f,h)=\int_K b(f(k),h(k))\,d\mu(k).
```
Here $\mu$ is a fixed left Haar measure on $K$. For every $v\in V$,
```math
\mathrm{Re}\,b(v,v)<0\ \Longrightarrow\ \exists f\in S,\ \mathrm{Re}\,H(f,f)<0,
```
```math
0<\mathrm{Re}\,b(v,v)\ \Longrightarrow\ \exists f\in S,\ 0<\mathrm{Re}\,H(f,f).
```
Consequently, if $b$ has both signs, then $H$ has both signs. For a Levi Harish-Chandra module with an invariant Hermitian form, these conclusions apply to the common space and Haar form of the [normalized parameter family](type_a_common_haar.md).

**Proof.** The complex defining representation $\tau$ of $K$ on $W=\mathbb C^{A\sqcup D}$ is faithful and smooth. Averaging an auxiliary Hermitian inner product makes $\tau$ unitary. Put $d=\dim_{\mathbb C}W>0$ and
```math
q(k)=\frac12+\frac{\mathrm{Re}\,\mathrm{tr}\,\tau(k)}{2d}.
```
Unitarity gives $0\le q(k)\le1$. Equality $q(k)=1$ forces every orthonormal basis vector to be fixed; faithfulness then gives $k=1$. Matrix coefficients of $\tau$ and its dual show that $q$ has finite-dimensional smooth translation span.

The compact-induction nonvanishing lemma, applied with this $q$, gives a section with nonzero value at the identity for every nonzero finite-dimensional smooth $C$-representation. Every nonzero smooth locally finite coefficient representation contains such a subrepresentation. Inclusion of its coefficient space gives a section for the original coefficients, still with nonzero value at the identity.

The image $R$ of evaluation is $C$-invariant, since $f(c)=\rho(c)f(1)$. Complete reducibility of smooth locally finite compact representations gives a $C$-invariant complement $T$ to $R$ in $V$. If $T\ne0$, the preceding nonvanishing assertion produces a section with values in $T$ and nonzero value at $1$. That value belongs to $R\cap T=0$, a contradiction. Hence $R=V$.

The Haar form is well defined. For each pair of sections, evaluate their finite-dimensional smooth translation spaces at $1$ and restrict $b$ to the resulting finite-dimensional images in $V$. The scalar pairing is therefore continuous on $K$, hence integrable. Linearity and conjugate symmetry follow from the corresponding properties of the integral.

For sign detection, restrict $b$ to a finite-dimensional smooth $C$-subrepresentation containing $v$. Relative to an invariant positive inner product, the negative spectral subspace of this restriction is $C$-invariant. A negative diagonal value makes that subspace nonzero. Apply the same nonvanishing lemma to it. The resulting section has nonpositive scalar self-pairing everywhere and strictly negative self-pairing at $1$. Continuity and positivity of Haar measure on nonempty open sets give a negative Haar diagonal. Apply this argument to $-b$ to obtain the positive assertion. $\square$

**Scope.** Nonvanishing is established for the actual common compact space, including infinite-dimensional inducing coefficients and empty individual blocks. Finite generation and the comparison with every classified standard module remain outstanding. The sign assertions concern the full induced space; the selected irreducible image and its first noncompact level still require the intertwiner comparisons. The [functoriality theorem](type_a_functoriality.md) proves uniqueness of the action family, pointwise functoriality for all parameters, faithfulness and preservation of surjections. The two authorized external assumptions are unchanged.
