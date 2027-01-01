---
id: classical_fpp.pair_hecke_enveloping
title: Enveloping actions and compact differentials from pair Hecke modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.pair_hecke_algebra
- classical_fpp.pair_hecke_local_units
- classical_fpp.compact_hecke_comodule
source:
  spans:
  - artifact: proof-classicalfpp-pairheckeenveloping
    locator: line 153, ClassicalFPP.PairHecke.reconstructed_compact_differential
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairHeckeEnveloping
  declarations:
  - ClassicalFPP.PairHecke.envelopingRepresentation
  - ClassicalFPP.PairHecke.envelopingRepresentation_apply
  - ClassicalFPP.PairHecke.envelopingRepresentation_compact
  - ClassicalFPP.PairHecke.envelopingRepresentation_natural
  - ClassicalFPP.PairHecke.reconstructed_compact_differential
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Enveloping actions and compact differentials from pair Hecke modules

**Statement.** Let $(\mathfrak g,K)$ be an algebraic pair satisfying the hypotheses of the ordered Hecke construction. Write $\pi$ for a left action of its Hecke algebra $\mathcal R(\mathfrak g,K)$ on a complex vector space $V$. Suppose that each $v\in V$ is fixed by $\pi([1\otimes e_t])$ for all sufficiently large finite sets $t$, where $e_t$ is the compact local identity with support $t$. Then $V$ carries a unital action $\rho$ of $U(\mathfrak g)$ satisfying
```math
\rho(u)v=\pi([u\otimes e_s])v
\quad\text{whenever }\pi([1\otimes e_s])v=v.
```
On every ordered pure tensor the original action satisfies $\pi([u\otimes f])=\rho(u)\pi([1\otimes f])$. Every intertwiner of the Hecke actions intertwines the reconstructed enveloping actions. For every compact tangent vector $Y$, the action of its image in $\mathfrak g$ agrees with contraction of the reconstructed compact coaction by the tangent functional of $Y$.

**Proof plan.**

1. Suppose $\pi([1\otimes e_s])v=v$. For all sufficiently large finite $t$, ordered multiplication gives $[u\otimes e_t][1\otimes e_s]=[u\otimes e_s]$. It follows that $\pi([u\otimes e_t])v$ eventually equals $\pi([u\otimes e_s])v$. Comparing any two choices at a common larger finite set proves independence of $s$.
2. Linearity follows by choosing a common $s$ for the vectors under consideration. To verify multiplicativity, choose $s$ fixing $v$ and then choose $t$ sufficiently large to fix $\rho(w)v$ and to have $[u\otimes e_t][w\otimes e_s]=[uw\otimes e_s]$. With $w=1$ and $f$ in place of $e_s$ in the second factor, the same product formula yields $\rho(u)\pi([1\otimes f])=\pi([u\otimes f])$.
3. An intertwiner carries a vector fixed by $[1\otimes e_s]$ to a vector fixed by the same element. The formula for $\rho$ gives equivariance. Finally, contraction of the compact coaction by the tangent functional of $Y$ acts on $v$ through its convolution with $e_s$. The compact differential relation in the Hecke quotient identifies this action with $\rho(\iota_{\mathfrak g}(Y))v$, where $\iota_{\mathfrak g}(Y)$ denotes the image of $Y$ in $U(\mathfrak g)$. $\square$

**Scope.** The recovered actions satisfy agreement on the compact differential. Equivariance of the Lie action for the full compact coaction gives the other compatibility required for a rational pair module.
