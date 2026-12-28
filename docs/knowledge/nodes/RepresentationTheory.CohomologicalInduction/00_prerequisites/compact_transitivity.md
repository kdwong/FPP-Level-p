---
id: classical_fpp.compact_transitivity
title: Transitivity of smooth locally finite coinduction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_section_evaluation
source:
  spans:
  - artifact: proof-classicalfpp-compactinductiontransitivity
    locator: line 127, ClassicalFPP.CompactSections.compactInducedTransitivity_natural
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactInductionTransitivity
  declarations:
  - ClassicalFPP.CompactSections.compactInducedTransitivity
  - ClassicalFPP.CompactSections.compactInducedTransitivity_apply
  - ClassicalFPP.CompactSections.compactInducedTransitivity_symm_apply
  - ClassicalFPP.CompactSections.compactInducedTransitivity_natural
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transitivity of smooth locally finite coinduction

**Theorem.** Let $C$ be a group, let $D,K$ be real Lie groups, let $i:C\to D$ be a group homomorphism, and let $j:D\to K$ be a smooth group homomorphism. Let $\rho$ be a complex representation of $C$ on a vector space $V$. No topology or finite-dimensionality is imposed on $V$.

For a representation $\tau$ of a Lie group $G$, let $\mathscr S_G(\tau)$ be the sum of its finite-dimensional invariant subspaces with smooth orbit maps. Each such subspace has its canonical finite-dimensional vector-space topology. For a group homomorphism $a:H\to G$ and an $H$-representation $\eta$ on $W$, write
$$
\operatorname{Coind}_a\eta
=\{f:G\to W:f(a(h)g)=\eta(h)f(g)\text{ for all }h\in H,\ g\in G\},
$$
with right translation $(R_xf)(g)=f(gx)$.

There is a complex linear $K$-equivariant isomorphism
$$
E_\rho:
\mathscr S_K\!\left(\operatorname{Coind}_j
 \mathscr S_D(\operatorname{Coind}_i\rho)\right)
\longrightarrow
\mathscr S_K(\operatorname{Coind}_{j\circ i}\rho),
$$
given by
$$
(E_\rho F)(k)=F(k)(1_D),\qquad
\bigl(E_\rho^{-1}f\bigr)(k)(d)=f(j(d)k).
$$
No compactness assumption is required.

For a $C$-intertwiner $T:V\to W$ from $\rho$ to a representation $\tau$, let $I_a(T)$ denote pointwise application of $T$ on the corresponding smooth locally finite coinduced spaces. Then
$$
E_\tau\circ I_j(I_i(T))=I_{j\circ i}(T)\circ E_\rho.
$$

**Proof.** Algebraic coinduction is transitive by the displayed formulas. Inclusion of the intermediate smooth locally finite part into $\operatorname{Coind}_i\rho$, followed by this algebraic isomorphism, gives a $K$-intertwiner. Images of finite-dimensional smooth subrepresentations are finite-dimensional and smooth. Thus $E_\rho$ restricts to the asserted map.

Finite sums of finite-dimensional smooth subrepresentations are again finite-dimensional and smooth. Thus every $f$ in the right-hand space belongs to a finite-dimensional smooth $K$-subrepresentation $A$. Its restriction along $j$ is a finite-dimensional smooth $D$-representation. Evaluation at $1_K$ and Frobenius reciprocity give the $D$-intertwiner
$$
A|_D\longrightarrow\operatorname{Coind}_i\rho,
\qquad v\longmapsto\bigl(d\longmapsto v(j(d))\bigr).
$$
Its image lies in $\mathscr S_D(\operatorname{Coind}_i\rho)$. A second application of Frobenius reciprocity gives a $K$-intertwiner from $A$ to the iterated coinduction, with formula $v\mapsto(k\mapsto(d\mapsto v(j(d)k)))$. Its image is finite-dimensional and smooth. Hence the proposed inverse takes $f$ into the left-hand space.

Evaluation at $d=1_D$ gives $E_\rho E_\rho^{-1}=1$. The equivariance identity $F(j(d)k)=R_dF(k)$ gives $E_\rho^{-1}E_\rho=1$. Finally, both sides of the naturality identity evaluate to $T(F(k)(1_D))$. $\square$

**Scope.** This theorem identifies the original smooth locally finite equivariant-function spaces and retains both inducing homomorphisms. The [normalizing character identities](nested_block_characters.md) are proved for actual nested real general linear parabolics. The [original nested Lie groups and compact intersections](nested_block_lie_groups.md) now have their smooth matrix and block identifications. The comparison of normalized ambient Lie algebra actions under induction in stages, finite generation, and comparisons with classified standard modules remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
