---
id: classical_fpp.lowest_type_existence
title: Existence of a lowest type from finite norm values
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.first_level_core
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1, the sum of full lowest and first-level isotypic spaces
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LowestTypes
  declarations:
  - ClassicalFPP.exists_minimum_of_finite_sublevels
  - ClassicalFPP.exists_lowest_compact_type
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence of a lowest type from finite norm values

**Statement.** Let $S$ be a nonempty set and $c:S\to\mathbb R$. If the set of values below every real bound is finite, then the minimum is attained.
$$
\bigl|\{c(s):s\in S,\ c(s)\le r\}\bigr|<\infty\ (\forall r\in\mathbb R)
\quad\Longrightarrow\quad
\exists s_0\in S\ \ \forall s\in S,\quad c(s_0)\le c(s).
$$
For occurring compact weights take $c(\mu)=\|\mu+2\rho_c\|^2$.

**Proof plan.**

1. Choose $s\in S$ and minimize the finite nonempty set of cost values at most $c(s)$. A representative of the minimum minimizes the cost on all of $S$. $\square$

**Scope.** The assertion concerns cost values, so repeated labels for the same representation cause no difficulty. Existence of an occurring rational compact type in every nonzero rational representation is also verified. For the Vogan norm, highest-weight existence and finiteness of bounded weight sets remain to be established for the concrete compact weight lattice.
