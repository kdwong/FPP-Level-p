---
id: classical_fpp.compact_restriction_zuckerman
title: Compact restriction and the Zuckerman adjunction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.abelian_pair_modules
- classical_fpp.rational_right_adjoints
source:
  spans:
  - artifact: proof-classicalfpp-compactrestrictionfunctor
    locator: line 162, ClassicalFPP.Representations.restrictCompactZuckermanAdjunction
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactRestrictionFunctor
  declarations:
  - ClassicalFPP.Representations.restrictCompact
  - ClassicalFPP.Representations.restrictCompactFunctor
  - ClassicalFPP.Representations.restrictCompactZuckermanAdjunction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact restriction and the Zuckerman adjunction

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs with a homomorphism $H\to K$ compatible with the inclusions into $\mathfrak g$ and its adjoint coactions. Denote restriction from $(\mathfrak g,K)$ to $(\mathfrak g,H)$ by $\operatorname{Res}$ and the algebraic Zuckerman functor by $\Gamma$. For each $(\mathfrak g,K)$-module $X$ and each $(\mathfrak g,H)$-module $Y$ there is a natural bijection
$$
\operatorname{Hom}_{(\mathfrak g,H)}(\operatorname{Res}X,Y)
\simeq \operatorname{Hom}_{(\mathfrak g,K)}(X,\Gamma Y).
$$

**Proof plan.**

1. Restrict the compact coaction along the map of coordinate algebras, keeping the action of $\mathfrak g$. The tangent and adjoint compatibility identities give the axioms of an algebraic pair module.
2. The Zuckerman universal property gives the bijection. Its inverse composes the restricted morphism with the counit, which gives naturality in both variables. $\square$

**Scope.** The adjunction is defined on all algebraic pair modules satisfying these hypotheses. [Knapp–Vogan, Introduction, §5](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)
