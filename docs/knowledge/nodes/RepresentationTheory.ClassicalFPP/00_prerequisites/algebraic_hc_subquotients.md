---
id: classical_fpp.algebraic_hc_subquotients
title: Finiteness of algebraic Harish–Chandra subquotients
kind: lemma
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_pair_subquotients
- classical_fpp.rational_compact_multiplicity
source:
  spans:
  - artifact: proof-classicalfpp-harishchandrasubquotients
    locator: line 35, ClassicalFPP.Representations.StableSubmodule.exact_inclusion_projection
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HarishChandraSubquotients
  - SharedGK.Subquotients.Subquotients
  - ClassicalFPP.CompactMultiplicityOneQuotients
  - ClassicalFPP.CompactMultiplicityOneSubquotients
  declarations:
  - ClassicalFPP.Representations.envelopingLinearMap
  - ClassicalFPP.Representations.StableSubmodule.exact_inclusion_projection
  - ClassicalFPP.Representations.exact_kernel
  - ClassicalFPP.Representations.exact_cokernel
  - ClassicalFPP.Representations.admissible_of_subquotient
  - ClassicalFPP.Representations.harishChandra_of_simple_subquotient
  - ClassicalFPP.Representations.compactHom_of_multiplicity_one
  - ClassicalFPP.Representations.nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
  - ClassicalFPP.Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of algebraic Harish–Chandra subquotients

**Definition.** Let $H=(\mathfrak g,K)$ be an [algebraic Harish–Chandra pair](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean#L209-L221). A rational $(\mathfrak g,K)$-module $X$ is admissible if $\operatorname{Hom}_K(T,X)$ is finite-dimensional for every irreducible finite-dimensional rational $K$-module $T$. An admissible module is a Harish–Chandra module if it is finitely generated over the universal enveloping algebra $U(\mathfrak g)$.

**Proposition.** For every short exact sequence
$$
0\longrightarrow U\longrightarrow V\longrightarrow W\longrightarrow 0
$$
of algebraic $(\mathfrak g,K)$-modules, $V$ is a Harish–Chandra module if and only if $U$ and $W$ are Harish–Chandra modules.

**Proof.** The full subcategory of Harish–Chandra modules is a Serre subcategory of the abelian category of algebraic $(\mathfrak g,K)$-modules. The assertion is precisely the [ABPTV criterion for short exact sequences](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Serre.lean#L130-L136). In applying it, the inclusion and the projection are $U(\mathfrak g)$-linear by [equivariance for the enveloping algebra](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Hom.lean#L63). $\square$

**Corollary.** Every subquotient of a Harish–Chandra module is a Harish–Chandra module. In particular, the kernel, image and cokernel of a morphism of Harish–Chandra modules are Harish–Chandra modules.

**Proof.** Apply the proposition first to the inclusion of a submodule and then to the projection onto its quotient. $\square$

**Lemma.** If $V$ is admissible, every subquotient of $V$ is admissible, even when $V$ is not finitely generated over $U(\mathfrak g)$.

**Proof.** Write the subquotient as a quotient $Q$ of a submodule $S\subseteq V$. For every irreducible finite-dimensional rational $K$-module $T$, the inclusion induces an injection $\operatorname{Hom}_K(T,S)\hookrightarrow\operatorname{Hom}_K(T,V)$. Since $K$ is reductive, $S\to Q$ splits as a map of rational $K$-modules. Thus $\operatorname{Hom}_K(T,S)\to\operatorname{Hom}_K(T,Q)$ is surjective. The two maps give the required finiteness. $\square$

**Lemma.** Let $T$ be a finite-dimensional rational $K$-module and let $V$ be an algebraic $(\mathfrak g,K)$-module. Write $E(W)=\operatorname{Hom}_K(T,W)$ for every such module $W$. Suppose that $\dim_{\mathbb C}E(V)=1$. Let $i:S\hookrightarrow V$ and $q:S\twoheadrightarrow Y$ be morphisms of $(\mathfrak g,K)$-modules with $E(Y)\ne 0$. Then the maps
$$
E(V)\xleftarrow{\,i_*\,}E(S)\xrightarrow{\,q_*\,}E(Y)
$$
induced by composition are isomorphisms.

**Proof.** The map $i_*$ is injective and $q_*$ is surjective by complete reducibility of the rational $K$-action. Hence $1\leq\dim E(Y)\leq\dim E(S)\leq\dim E(V)=1$. Both maps are therefore isomorphisms. $\square$

**Corollary.** Suppose in addition that $T$ is irreducible and that the complex points of $K$ separate regular functions. Any two irreducible subquotients of $V$ containing $T$ are isomorphic.

**Proof.** Choose $0\ne b\in E(V)$ and $t\in T$ with $b(t)\ne 0$. Let $N$ be the smallest $(\mathfrak g,K)$-submodule of $V$ containing $b(t)$. For either realization $V\xleftarrow{i}S\xrightarrow{q}Y$, the lemma gives $a\in E(S)$ with $i a=b$ and $q a\ne 0$. Since $T$ is irreducible, $q a(t)\ne 0$. Thus $N\subseteq i(S)$ and $q i^{-1}|_N$ is a nonzero morphism to $Y$, hence is surjective. Another application of the lemma gives $\dim E(N)=1$.

Write $q_j:N\twoheadrightarrow Y_j$ for the two quotient maps and choose a generator $c$ of $E(N)$. By the lemma, $q_1c$ and $q_2c$ are nonzero. For every $f\in E(N)$, writing $f=\lambda c$ gives $q_j f=\lambda q_jc$ for both $j=1,2$. The [ABPTV uniqueness theorem for simple quotients](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/SimpleQuotients.lean#L62-L71) yields an isomorphism commuting with the group and Lie algebra actions. $\square$
