---
id: classical_fpp.relative_pbw_balancing
title: Relative PBW coordinates after imposing the diagonal Lie algebra relations
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_enveloping_filtration
- classical_fpp.relative_chain_coordinates
- classical_fpp.exterior_action_product
source:
  spans:
  - artifact: proof-classicalfpp-relativeenvelopingcoordinates
    locator: line 69, ClassicalFPP.LieCochain.relativeEnvelopingPBWCoordinates_map_filtration
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativePBWBalance
  - ClassicalFPP.RelativePBWLeft
  - ClassicalFPP.ExteriorLieAction
  - ClassicalFPP.RelativeEnvelopingCoordinates
  declarations:
  - ClassicalFPP.envelopingBalance_mkQ
  - ClassicalFPP.relativePBWBalanceEquiv
  - ClassicalFPP.relativeLeftPBWCoordinates_factor
  - ClassicalFPP.relativeLeftPBWCoordinates_left_mul
  - ClassicalFPP.enveloping_free_on_left
  - ClassicalFPP.LieCochain.exteriorActionLieHom
  - ClassicalFPP.LieCochain.relativeExteriorAction
  - ClassicalFPP.LieCochain.relativeEnvelopingPBWCoordinates_map_filtration
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Relative PBW coordinates after imposing the diagonal Lie algebra relations

**Statement.** Let $\mathfrak h\subseteq\mathfrak a$ be a complex Lie subalgebra, let $V$ be an $\mathfrak h$-module, and choose ordered bases of $\mathfrak h$ and of a vector space complement to $\mathfrak h$. In $V\otimes_{\mathbb C}U(\mathfrak a)$ impose the relations
```math
(xv)\otimes u-v\otimes u x,\qquad x\in\mathfrak h,\quad v\in V,\quad u\in U(\mathfrak a).
```
The quotient is linearly isomorphic to the direct sum of copies of $V$ indexed by the complement monomials. If $m_\alpha$ denotes such a monomial, the class of $v\otimes m_\alpha c$, with $c\in U(\mathfrak h)$, corresponds to $cv$ in the summand indexed by $\alpha$. The exterior action of $\mathfrak h$ on $\bigwedge^n(\mathfrak a/\mathfrak h)$ is a Lie algebra representation, so it supplies such a coefficient module. In these exterior coordinates the coefficient filtration of degree $p$ is the direct sum of the summands indexed by exponents $\alpha$ with $|\alpha|\le p$.

**Proof plan.**

1. The defining relations move each generator of $U(\mathfrak h)$ from the right of the enveloping factor to the action on $V$. Induction on products and sums does the same for every $c\in U(\mathfrak h)$. Relative Poincaré–Birkhoff–Witt coordinates therefore give the asserted map and its inverse, which places a vector in the class of its complement monomial.
2. The action of an endomorphism on exterior products satisfies the Leibniz rule. The commutator of two such actions is the action of their commutator, first on degree one and hence on all exterior products. Compose with the adjoint action on $\mathfrak a/\mathfrak h$. $\square$

**Scope.** These are the algebraic relative chain terms prior to imposing the full rational compact group coinvariants.

**Lemma.** The enveloping algebra $U(\mathfrak a)$ is free as a left $U(\mathfrak h)$-module. Relative to the ordered complement monomials $m_\alpha$, a left basis consists of the elements $S(m_\alpha)$, where $S$ is the enveloping anti-involution determined by $S(x)=-x$ for $x\in\mathfrak a$.

**Proof.** Apply $S$ to the right relative Poincaré–Birkhoff–Witt coordinates. The right expansion of $S(u)$ is uniquely of the form $\sum_\alpha m_\alpha c_\alpha$ with $c_\alpha\in U(\mathfrak h)$. Applying $S$ again gives $u=\sum_\alpha S(c_\alpha)S(m_\alpha)$. The coefficients are unique, and left multiplication by $U(\mathfrak h)$ acts on each coefficient by left multiplication. $\square$
