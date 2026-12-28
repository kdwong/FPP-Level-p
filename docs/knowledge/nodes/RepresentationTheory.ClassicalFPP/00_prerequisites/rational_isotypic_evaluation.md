---
id: classical_fpp.rational_isotypic_evaluation
title: Full isotypic evaluation at arbitrary multiplicity
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_point_representations
- classical_fpp.rational_compact_multiplicity
source:
  spans:
  - artifact: proof-classicalfpp-rationalisotypicevaluation
    locator: line 79, ClassicalFPP.CompactType.finrank_isotypic
lean:
  repository: fpp
  modules:
  - ClassicalFPP.FiniteIsotypicEvaluation
  - ClassicalFPP.RationalIsotypicEvaluation
  declarations:
  - ClassicalFPP.multiplicityEvaluation_injective
  - ClassicalFPP.isotypicEvaluationEquiv
  - ClassicalFPP.RationalComodule.evaluation_injective
  - ClassicalFPP.RationalComodule.evaluationEquiv
  - ClassicalFPP.CompactType.multiplicityEvaluationEquiv
  - ClassicalFPP.CompactType.isotypic_finite
  - ClassicalFPP.CompactType.finrank_isotypic
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Full isotypic evaluation at arbitrary multiplicity

**Statement.** Let $U$ be a finite-dimensional irreducible complex representation of a group $G$, let $X$ be any complex representation, and set $M=\operatorname{Hom}_G(U,X)$. Evaluation identifies $M\otimes_{\mathbb C}U$ with the full $U$-isotypic subspace of $X$, including when $M$ is infinite-dimensional. The same assertion holds for rational representations of a commutative complex Hopf algebra separated by its complex points. For an admissible rational compact representation, every full isotypic space is finite-dimensional and

$$
\dim X[\tau]=\dim\operatorname{Hom}_K(V_\tau,X)\,\dim V_\tau.
$$

**Proof plan.**

1. At finite multiplicity, evaluation onto its image is surjective. ABPTV's isotypic dimension theorem and Schur's lemma identify the dimensions and give injectivity.
2. Any tensor is represented in $P\otimes U$ for a finite-dimensional subspace $P\subset M$. Its evaluation image $S$ is finite-dimensional and $G$-invariant. The map $P\to\operatorname{Hom}_G(U,S)$ is injective, and remains injective after tensoring with $U$. Apply the finite-dimensional result to $S$.
3. Transfer the evaluation map through the equivalence between rational and pointwise intertwiners. The dimension formula follows from the dimension of a tensor product. $\square$

**Scope.** The evaluation equivalence requires neither finite multiplicity nor complete reducibility of $X$. Admissibility is used only for finiteness of the compact isotypic spaces. Exhaustion by isotypic spaces is the separate semisimplicity assertion.
