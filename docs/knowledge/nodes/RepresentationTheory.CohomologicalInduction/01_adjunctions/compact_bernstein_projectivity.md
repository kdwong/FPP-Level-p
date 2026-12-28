---
id: classical_fpp.compact_bernstein_projectivity
title: Projective resolutions under Lie restriction at the compact Levi group
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.lie_restriction_induction
- classical_fpp.compact_lie_zuckerman
- classical_fpp.compact_tangent_conjugation
- classical_fpp.compact_rational_splitting
source:
  spans:
  - artifact: proof-classicalfpp-compactbernsteinprojectivity
    locator: line 43, ClassicalFPP.ProperThetaStableParabolic.restrictLeviToCompactLie_preservesProjectiveObjects
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactBernsteinProjectivity
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.restrictLeviToCompactLie_preservesProjectiveObjects
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projective resolutions under Lie restriction at the compact Levi group

**Lemma.** Let $M=L\cap K$ be the compact Levi group of a proper $\theta$-stable parabolic in the algebraic Cartan pair $(\mathfrak g,K)$. Suppose that complex points separate the coordinate Hopf algebras of $M$ and $K$, and that the coordinate Hopf algebra of $M$ admits a normalized left integral. Restriction from $(\mathfrak g,M)$ to $(\mathfrak k,M)$ preserves projective objects and sends projective resolutions to projective resolutions.

**Proof.** The image of the tangent Lie algebra of $M$ in $\mathfrak g$ is invariant under the algebraic point actions by equivariance of tangent conjugation. Separation by points makes this image a rational adjoint submodule. Its tangent inclusion is surjective by construction. The exactness and projectivity assertions for Lie restriction at fixed compact group apply to $\mathfrak k\subseteq\mathfrak g$. $\square$
