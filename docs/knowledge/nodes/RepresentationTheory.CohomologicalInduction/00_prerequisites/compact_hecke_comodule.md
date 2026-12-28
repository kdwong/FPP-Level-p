---
id: classical_fpp.compact_hecke_comodule
title: Rational coactions from compact Hecke modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_algebra
- classical_fpp.pair_hecke_algebra
- classical_fpp.algebraic_cohomology_def
source:
  spans:
  - artifact: proof-classicalfpp-compactheckecomodule
    locator: line 335, ClassicalFPP.CompactHecke.rationalCoaction_natural
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHeckeComodule
  - ClassicalFPP.PairHeckeCompact
  declarations:
  - ClassicalFPP.CompactHecke.rationalCoaction
  - ClassicalFPP.CompactHecke.tensor_eq_of_compact_components
  - ClassicalFPP.CompactHecke.rationalCoaction_component_of_fixed
  - ClassicalFPP.CompactHecke.rationalCoaction_component
  - ClassicalFPP.PairHecke.compactInclusion
  - ClassicalFPP.PairHecke.compactCoaction
  - ClassicalFPP.PairHecke.compactCoaction_component
  - ClassicalFPP.CompactHecke.rationalCoaction_natural
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational coactions from compact Hecke modules

**Statement.** Let $C=\bigoplus_{i\in I}C_i$ be an internal direct sum of finite-dimensional complex coalgebras. Let $\mathcal R(C)\subset C^*$ be the convolution algebra of linear functionals that vanish on all but finitely many summands. For finite $s\subset I$, let $e_s$ be the functional equal to the counit on the summands in $s$ and zero on the others. Suppose $V$ is a left $\mathcal R(C)$-module and each $v\in V$ is fixed by $e_t$ for all sufficiently large finite $t$. Then $V$ carries a right $C$-coaction $\delta$ such that
$$
(\operatorname{id}_V\otimes f)\delta(v)=fv
\qquad\text{for every } f\in \mathcal R(C).
$$
Every intertwiner of the given left actions is a morphism for the recovered coactions.

**Proof plan.**

1. For $e_sv=v$, express $f*e_s$ in the coordinate bases of the finitely many dual spaces $C_i^*$ with $i\in s$, using extension by zero for each coordinate functional. The resulting finite sum defines $\delta(v)\in V\otimes C$ by the formula $(\operatorname{id}\otimes f)\delta(v)=(f*e_s)v$ for every $f\in C^*$. Centrality of the compact local identities makes the contractions independent of $s$. Contraction by compact functionals separates tensors, since all coalgebra coefficients of a tensor lie in a finite sum of summands. Thus the formula defines $\delta(v)$ independently of $s$. Choosing a common finite set of summands for two vectors proves additivity, and the same formula proves homogeneity.
2. The map $f\mapsto f*e_s$ is multiplicative. Moreover, $e_s$ fixes the image of its action on $v$. Two contractions therefore identify both sides of coassociativity with the action of the convolution product on $v$. Contraction with the counit recovers $e_sv=v$.
3. If a map intertwines the compact Hecke actions, a local identity for $v$ also fixes its image. The contraction formula then shows that the map intertwines the coactions. $\square$

**Scope.** The compact convolution algebra maps into the pair Hecke algebra by $f\mapsto[1\otimes f]$. Restriction along this map gives the rational compact coaction on any pair Hecke module with the stated local identities. [Januszewski, §§1.3–1.4](https://arxiv.org/pdf/1604.04253)
