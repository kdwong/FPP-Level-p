---
id: classical_fpp.admissible_schur
title: The algebraic Schur lemma for admissible Harish–Chandra modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.compact_type_exhaustion
- classical_fpp.rational_isotypic_evaluation
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: source-admissible-schur
    locator: line 26, ClassicalFPP.ABPTV.endomorphism_scalar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AdmissibleSchur
  - ClassicalFPP.FiniteCompactAverage
  - ClassicalFPP.AlgebraicHermitianScalarUniqueness
  - AlgebraicFPP.HCAdmissibleSchur
  - AlgebraicFPP.HCConnectedHarishChandraCharacter
  declarations:
  - ClassicalFPP.CompactType.map_isotypic_le
  - ClassicalFPP.Representations.IsIrreducible.joint
  - ClassicalFPP.Representations.IsIrreducible.scalar
  - ClassicalFPP.Representations.finite_endomorphism_scalar
  - ClassicalFPP.Representations.endomorphism_scalar_of_finiteMultiplicity
  - ClassicalFPP.ABPTV.endomorphism_scalar_of_occurring_type
  - ClassicalFPP.ABPTV.endomorphism_scalar
  - ClassicalFPP.ABPTV.exists_infinitesimalCharacter_of_connected
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic Schur lemma for admissible Harish–Chandra modules

**Theorem.** Let $(\mathfrak g,K)$ be an [algebraic Harish–Chandra pair](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean#L209-L221) with $K$ reductive, and suppose that the complex points of $K$ separate its regular functions. Let $X$ be an irreducible $(\mathfrak g,K)$-module. Suppose that $\dim_{\mathbb C}\operatorname{Hom}_K(T,X)<\infty$ for every irreducible finite-dimensional rational $K$-module $T$. Then every $(\mathfrak g,K)$-endomorphism of $X$ is a scalar multiple of the identity.

**Proof.** Let $M$ be the free monoid on the disjoint union $K(\mathbb C)\sqcup\mathfrak g$. Let each generator act on $X$ by the corresponding group or Lie algebra operator. An $M$-invariant subspace is stable under both actions and hence is either zero or $X$. Thus the representation of $M$ is irreducible. Its image contains the operators representing $K(\mathbb C)$, and every endomorphism in the assertion commutes with all of $M$. The [ABPTV commutant theorem](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/AdmissibleCommutant.lean#L23-L24) now gives the assertion. $\square$

**Corollary.** The assertion holds for an irreducible Harish–Chandra module and for any irreducible finite-dimensional algebraic pair module, without a connectedness hypothesis on $K$.

**Proof.** A Harish–Chandra module is admissible by definition. When $X$ is finite-dimensional, $\operatorname{Hom}_K(T,X)$ is a subspace of the finite-dimensional space $\operatorname{Hom}_{\mathbb C}(T,X)$. $\square$

**Corollary.** Let $\mathfrak g$ be the complexification of a finite-dimensional real semisimple Lie algebra $\mathfrak g_0$. Suppose that $(\mathfrak g,K)$ arises from an [algebraic Cartan pair](../../../../../lean/ClassicalFPP/ClassicalGroup.lean#L73-L87) for $\mathfrak g_0$. Assume that the complex points of $K$ separate regular functions and that the coordinate ring $\mathbb C[K]$ has no idempotents other than $0$ and $1$. Every irreducible Harish–Chandra module $X$ has an infinitesimal character. That is, there exists a complex algebra homomorphism
$$
\chi: Z(U(\mathfrak g))\longrightarrow\mathbb C
\qquad\text{such that}\qquad
zv=\chi(z)v\quad(z\in Z(U(\mathfrak g)),\ v\in X).
$$

**Proof.** Each $z\in Z(U(\mathfrak g))$ commutes with the action of $\mathfrak g$ and hence with the differential of the $K$-action. By the [intertwining criterion for a connected algebraic group](../../../../../lean/ClassicalFPP/CartanPairConnectedIntertwiners.lean#L25-L32), the corresponding operator commutes with $K$. The [ABPTV theorem on the action of the center](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/HarishChandraCenter.lean#L85-L93) now gives $\chi$. $\square$
