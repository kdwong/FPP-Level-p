---
id: classical_fpp.algebraic_hc_subquotients
title: Finiteness of algebraic Harish–Chandra subquotients
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_pair_subquotients
- classical_fpp.rational_compact_multiplicity
source:
  spans:
  - artifact: proof-classicalfpp-harishchandrasubquotients
    locator: line 55, ClassicalFPP.Representations.StableSubmodule.exact_inclusion_projection
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HarishChandraSubquotients
  - SharedGK.Subquotients
  - SharedGK.SubquotientCriterion
  declarations:
  - Langlands.HarishChandra.harishChandra_iff_of_shortExact
  - ClassicalFPP.Representations.envelopingLinearMap
  - ClassicalFPP.Representations.StableSubmodule.exact_inclusion_projection
  - ClassicalFPP.Representations.exact_kernel
  - ClassicalFPP.Representations.exact_cokernel
  - ClassicalFPP.Representations.admissible_of_subquotient
  - ClassicalFPP.Representations.harishChandra_of_simple_subquotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of algebraic Harish–Chandra subquotients

**Proposition.** Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. For every short exact sequence
$$
0\longrightarrow U\longrightarrow V\longrightarrow W\longrightarrow 0
$$
of algebraic $(\mathfrak g,K)$-modules, $V$ is a Harish–Chandra module if and only if $U$ and $W$ are Harish–Chandra modules.

**Proof.** Since $K$ is reductive over $\mathbb C$, the functor $\operatorname{Hom}_K(T,-)$ is exact on rational $K$-modules for each irreducible finite-dimensional rational $K$-module $T$. In particular, the multiplicity space of $T$ in $V$ is finite-dimensional if and only if the corresponding spaces for $U$ and $W$ are finite-dimensional.

The universal enveloping algebra $U(\mathfrak g)$ is left Noetherian by the Poincaré–Birkhoff–Witt theorem and the finite dimensionality of $\mathfrak g$. If $V$ is finitely generated, so are its submodule $U$ and its quotient $W$. Conversely, a finite generating set of $U$, together with lifts to $V$ of a finite generating set of $W$, generates $V$. Applying both assertions gives the claimed equivalence. $\square$

**Corollary.** Every subquotient of a Harish–Chandra module is a Harish–Chandra module. In particular the kernel, image and cokernel of a morphism of Harish–Chandra modules are Harish–Chandra modules.

**Proof.** Apply the proposition first to the inclusion of a submodule and then to its quotient map. $\square$
