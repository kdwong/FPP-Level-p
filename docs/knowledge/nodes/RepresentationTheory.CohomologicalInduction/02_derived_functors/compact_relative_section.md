---
id: classical_fpp.compact_relative_section
title: A rationally equivariant section and the projected adjoint trace
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_exterior_pair
- classical_fpp.relative_projected_boundary
- classical_fpp.compact_rational_splitting
source:
  spans:
  - artifact: proof-classicalfpp-compactrelativesection
    locator: line 34, ClassicalFPP.LieCochain.exists_compactRelativeSection
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativeProjectedTrace
  - ClassicalFPP.CompactRelativeSection
  declarations:
  - ClassicalFPP.LieCochain.trace_projectedBracket
  - ClassicalFPP.LieCochain.exists_compactRelativeSection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A rationally equivariant section and the projected adjoint trace

**Statement.** Let $H$ be the smaller algebraic compact group in a pair of compact Lie algebras $\mathfrak h\subseteq\mathfrak k$. Assume that its complex points separate its coordinate algebra, that a normalized left Hopf integral exists, and that its tangent map surjects onto $\mathfrak h$. Assume the infinitesimal adjoint action of $H$ on $\mathfrak k$ is the bracket action. Write $q:\mathfrak k\to A=\mathfrak k/\mathfrak h$ for the quotient. Then $q$ admits a rationally equivariant linear section $s$. With the projected bracket $b_A(x,y)=q[sx,sy]$, one has
$$
\operatorname{tr}_A b_A(x,-)=\operatorname{tr}_{\mathfrak k}\operatorname{ad}(sx).
$$

**Proof plan.**

1. The quotient $q$ is colinear, so normalized averaging gives a colinear section. Compatibility with tangent actions makes its image stable under the adjoint action of $\mathfrak h$.
2. For $D=\operatorname{ad}(sx)$ and $E=1-sq$, the bracket with $\mathfrak h$ takes values in the image of $s$, so $EDE=0$. Cyclicity of the trace and $E^2=E$ give $\operatorname{tr}(DE)=0$. Cyclicity also identifies $\operatorname{tr}_A(qDs)$ with $\operatorname{tr}_{\mathfrak k}(Dsq)$. Adding the two traces gives the asserted formula. $\square$

**Scope.** The trace formula identifies the coefficient trace in the projected exterior differential with the ambient adjoint trace on lifted vectors. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
