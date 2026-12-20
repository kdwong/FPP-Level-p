---
id: classical_fpp.compact
title: Exact compact multiplicities
kind: proposition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact_points_integral
- classical_fpp.compact_restriction_semisimple
- classical_fpp.compact_type_exhaustion
- classical_fpp.rational_compact_multiplicity
- classical_fpp.rational_isotypic_evaluation
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 3, 7, Definition 2.1, Lemma 3.10 and equation (3.4)
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactGroupMultiplicity
  - ClassicalFPP.CompactPointZariskiClosure
  - ClassicalFPP.FiniteIsotypicEvaluation
  - ClassicalFPP.RationalIsotypicEvaluation
  - ClassicalFPP.ExactCompactMultiplicities
  declarations:
  - ClassicalFPP.compactGroupMultiplicity_exact
  - ClassicalFPP.isotypicEvaluationEquiv
  - ClassicalFPP.isotypicSubrepresentation_asSubmodule
  - ClassicalFPP.compactGroup_isotypic_decomposition
  - ClassicalFPP.CompactHecke.isLinearlyReductive_zariskiClosure
  - ClassicalFPP.CompactHecke.zariskiClosure_intertwinerEquiv
  - ClassicalFPP.CompactType.multiplicityEvaluationEquiv
  - ClassicalFPP.CompactType.isomorphismSetoid_iff
  - ClassicalFPP.CompactType.isotypic_isInternal
  - ClassicalFPP.compactMultiplicity_exact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exact compact multiplicities

**Proposition.** Let $K$ be a compact Lie group, possibly disconnected, and let $X$ be a smooth locally finite complex representation of $K$. For each isomorphism class $\tau$ of irreducible finite-dimensional complex $K$-representations, choose a representative $V_\tau$. Put $M_\tau(X)=\operatorname{Hom}_K(V_\tau,X)$, and let $X[\tau]$ be the sum of the subrepresentations of $X$ isomorphic to $V_\tau$. The functor $M_\tau$ preserves short exact sequences. Evaluation and addition give the respective isomorphisms
$$
M_\tau(X)\otimes_{\mathbb C}V_\tau \xrightarrow{\ \sim\ } X[\tau],
\qquad
\bigoplus_\tau X[\tau]\xrightarrow{\ \sim\ }X.
$$
The same conclusions hold for rational representations over a linearly reductive complexified coordinate Hopf algebra whose complex points separate its elements. In this case $\tau$ ranges over the rational isomorphism classes and the morphisms are rational intertwiners.

**Proof.** Complete reducibility of a smooth locally finite representation of $K$ gives an equivariant section of every quotient map. Composition with the section lifts each intertwiner into the quotient. Composition with the inclusion identifies the intertwiners into its kernel. This proves exactness. By Schur’s lemma, evaluation on a finite sum of copies of $V_\tau$ identifies its multiplicity space tensored with $V_\tau$ with the sum. Every relation in the tensor product uses finitely many intertwiners, whose images lie in a finite-dimensional subrepresentation. Hence evaluation on $X$ is injective, and its image is $X[\tau]$. Complete reducibility gives the sum over all $\tau$. Distinct isotypic components are independent, so the sum is direct.

For rational representations, linear reductivity gives equivariant lifting from finite-dimensional comodules and exhaustion by simple subcomodules. Point separation identifies rational intertwiners and subcomodules with the intertwiners and invariant subspaces for the point action. The evaluation and independence assertions therefore apply to rational isomorphism classes. An absent class contributes the zero subspace. $\square$

**Scope.** For the coordinate algebra of the complex Zariski closure of the compact image, compact points separate regular functions and Haar averaging gives linear reductivity. Restriction identifies rational morphisms of the restricted representations with intertwiners for the full compact group. For a separately specified reduced real coordinate algebra, Zariski density of the compact subgroup suffices for this identification after complexification.
