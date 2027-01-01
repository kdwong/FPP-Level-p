---
id: classical_fpp.lowest_weight_lattice
title: Bounded weight lattices and existence of lowest types
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_highest_weights
- classical_fpp.lowest_type_existence
source:
  spans:
  - artifact: proof-classicalfpp-lowestweightlattice
    locator: line 50, ClassicalFPP.exists_lowest_rational_compact_type_of_lattice
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LowestWeightLattice
  declarations:
  - ClassicalFPP.finite_positiveForm_lattice_sublevels
  - ClassicalFPP.exists_lowest_rational_compact_type_of_lattice
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Bounded weight lattices and existence of lowest types

**Statement.** Let $E$ be a finite-dimensional real vector space with basis $b_1,\ldots,b_d$, let $L=\sum_i\mathbb Zb_i$, and let $B$ be a symmetric positive definite bilinear form. For every $a\in E$ and $r\in\mathbb R$, the set

```math
\{\lambda\in L:B(\lambda+a,\lambda+a)\le r\}
```

is finite. Consequently, a nonzero rational compact representation has a lowest occurring type for the cost $B(\mu+2\rho_c,\mu+2\rho_c)$ whenever its occurring highest weights lie in such an integral basis lattice in the real vector space underlying the dual compact Cartan algebra. Here $\rho_c$ is half the sum of the chosen positive compact roots. Compact-type labels need not be unique.

**Proof plan.**

1. Use $B$ as the inner product and apply the existing finiteness theorem for the intersection of a basis lattice with a bounded ball centred at $-a$. The image under the cost function is finite. Apply the proved minimum theorem and existence of an occurring highest weight. $\square$

**Scope.** Bounded finiteness is proved for every supplied integral basis lattice and every symmetric positive definite weight form. It remains to place the concrete compact highest weights of the manuscript in the specified lattice, including central characters and finite-cover conventions.
