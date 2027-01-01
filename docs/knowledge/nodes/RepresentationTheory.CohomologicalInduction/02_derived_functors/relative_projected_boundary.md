---
id: classical_fpp.relative_projected_boundary
title: The boundary and differential on a complement
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_chain_coordinates
- classical_fpp.lie_chain_boundary
- classical_fpp.relative_lie_cohomology
source:
  spans:
  - artifact: proof-classicalfpp-relativeprojectedboundary
    locator: line 56, ClassicalFPP.LieCochain.boundary_projected
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativeProjectedBoundary
  declarations:
  - ClassicalFPP.LieCochain.projectedBracket
  - ClassicalFPP.LieCochain.differential_projected_apply
  - ClassicalFPP.LieCochain.boundary_projected
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The boundary and differential on a complement

**Statement.** Let $p\colon W\to A$ and $s\colon A\to W$ be linear maps of complex vector spaces with $ps=1_A$. Let $b$ be a skew bilinear bracket on $W$ and $\rho$ a linear coefficient action on $U$. Define $b_A(x,y)=p(b(sx,sy))$ and $\rho_A(x)=\rho(sx)$. Write $p^*$ and $s^*$ for pullback of alternating cochains and $p_*$ and $s_*$ for the induced maps on exterior chains, with identity on coefficients. In every degree one has
```math
s^* d_{b,\rho} p^*=d_{b_A,\rho_A},
\qquad
p_*\,\partial_{b,\rho}\,s_*=\partial_{b_A,\rho_A}.
```

**Proof plan.**

1. In the cochain formula each omitted argument contributes the lifted action $\rho(sx)$. The bracket terms project to $b_A(x,y)$, and every other argument is restored by $ps=1_A$.
2. Transpose the cochain identity by evaluation on exterior chains to obtain the boundary formula. $\square$

**Scope.** The identities hold for any linear section of the projection. Application to relative compact chains requires a section equivariant for the smaller compact group and descent through its rational relations. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
