---
id: classical_fpp.exterior_volume_boundary
title: The complementary-degree boundary and differential identity
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.exterior_trace_differential
- classical_fpp.lie_chain_cartan
- classical_fpp.relative_chain_coordinates
- classical_fpp.complementary_exterior_duality
source:
  spans:
  - artifact: proof-classicalfpp-signedhomology
    locator: line 14, ClassicalFPP.signedHomologyIso
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExteriorVolumeChain
  - ClassicalFPP.DeterminantChainContraction
  - ClassicalFPP.SignedHomology
  declarations:
  - ClassicalFPP.LieCochain.volumeChainMap
  - ClassicalFPP.LieCochain.volumeChainMap_insertion
  - ClassicalFPP.LieCochain.volumeChainMap_diagonal
  - ClassicalFPP.LieCochain.volumeChainMap_boundary
  - ClassicalFPP.LieCochain.determinantChainContraction_apply
  - ClassicalFPP.LieCochain.determinantChainContraction_boundary
  - ClassicalFPP.signedHomologyIso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The complementary-degree boundary and differential identity

**Statement.** Let $W$ be a complex vector space of dimension $m$, let $b$ be a skew bilinear bracket on $W$, and let $\rho\colon W\to\mathrm{End}_{\mathbb C}(U)$ be linear. Write $\sigma(x)=\rho(x)-\mathrm{tr}(b(x,-))\,1_U$. For a linear functional $\omega$ on $\bigwedge^m W$, let $\lambda_j$ be the linear map from $\bigwedge^j W\otimes U$ to the space of $U$-valued alternating cochains of degree $m-j$ given by
```math
\lambda_j(a\otimes u)(y_1,\ldots,y_{m-j})
=\omega(a\wedge y_1\wedge\cdots\wedge y_{m-j})u .
```
Let $\partial_\sigma$ be the exterior boundary defined by the negative dual action of $\sigma$, and let $d_\rho$ be the Chevalley–Eilenberg differential for $\rho$ and the prescribed bracket $b$. For $1\le j\le m$ one has
```math
\lambda_{j-1}\partial_\sigma=(-1)^j d_\rho\lambda_j.
```
The same identity holds with the dual determinant line $D=(\bigwedge^m W)^\vee$ as a chain coefficient. The contraction is linear on $\bigwedge^j W\otimes(D\otimes U)$, and the boundary uses the action on $D\otimes U$ given by $x\cdot(\omega\otimes u)=\omega\otimes\sigma(x)u$.

**Proof plan.**

1. If $\epsilon_x$ prepends $x$ to a chain and $\iota_x$ inserts $x$ in a cochain, exterior anticommutativity gives $\lambda_{j+1}\epsilon_x=(-1)^j\iota_x\lambda_j$. The diagonal action for $\sigma$ corresponds under $\lambda_j$ to the Lie derivative for $\rho$, because the action of $b(x,-)$ on the top exterior power is its trace.
2. In chain degree one the chain Cartan identity gives $\partial_\sigma\epsilon_x=-D_x$. The cochain Cartan identity in top degree gives $\mathcal L_x=d_\rho\iota_x$, since the differential out of top degree vanishes by alternation. This proves the formula in chain degree one.
3. In positive higher degrees apply $\partial_\sigma\epsilon_x=-D_x-\epsilon_x\partial_\sigma$ to a chain of degree $j$. The induction hypothesis and the insertion identity give $\lambda_j\epsilon_x\partial_\sigma=-\iota_xd_\rho\lambda_j$. The cochain Cartan identity then gives $\lambda_j\partial_\sigma\epsilon_x=-d_\rho\iota_x\lambda_j$. Apply the insertion identity again. Exterior products of the form $\epsilon_x(a)$ span the required exterior power, so the identity holds for all chains.
4. Extend a functional in $D$ to the full exterior algebra along a linear retraction of the degree-$m$ inclusion. In complementary degrees only its restriction to degree $m$ enters the contraction. For each $\omega\in D$, the map $u\mapsto\omega\otimes u$ intertwines the stated coefficient actions. Naturality of the boundary and linearity give the identity on $\bigwedge^j W\otimes(D\otimes U)$.
5. For a three-term comparison, rescale the outer isomorphisms by the two invertible factors to obtain commuting squares. Functoriality then gives the isomorphism on the middle homology. $\square$

**Scope.** This is the exterior differential calculation for a prescribed skew bracket. The relative quotient and its rational compact equivariance require comparison with the projected bracket on a compact-invariant complement. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
