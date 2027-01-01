---
id: classical_fpp.reductive_levi_tensor_polynomial
title: Central polynomial for a tensor product over the reductive Levi
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.central_shift_polynomial
- classical_fpp.levi_cartan_specialization
source:
  spans:
  - artifact: proof-classicalfpp-paraboliclevitensorpolynomial
    locator: line 111, ClassicalFPP.ProperThetaStableParabolic.tensor_shiftProduct_aeval_eq_zero_of_leviInfinitesimalCharacter
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicLeviTensorPolynomial
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.tensor_shiftProduct_aeval_eq_zero_of_leviInfinitesimalCharacter
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Central polynomial for a tensor product over the reductive Levi

**Statement.** Let $\mathfrak l$ be the reductive Levi, let $\mathfrak h$ be its Cartan subalgebra, and let $\rho_{\mathfrak l}$ be the half-sum of its positive roots. Let $E$ be a finite-dimensional $\mathfrak l$-module with a Cartan weight basis indexed by $I$, of weights $\mu_i$, and let $V$ be any $\mathfrak l$-module of infinitesimal character at $\lambda$. Write $\chi^{\mathfrak l}_\nu(z)$ for the evaluation of the opposite Cartan representative of a central element $z$ at $\nu+\rho_{\mathfrak l}$. On $E\otimes V$, the diagonal action $z_{E\otimes V}$ of $z$ satisfies
```math
\prod_{i\in I}\bigl(z_{E\otimes V}-\chi^{\mathfrak l}_{\lambda+\mu_i}(z)1\bigr)=0.
```

**Proof plan.**

1. For each restriction $\eta$ of a weight of $E$ to the Levi center $\mathfrak z$, take the joint eigenspace $E_\eta$ for that restriction. Its Cartan weight basis is the corresponding subfamily of the basis of $E$. It is a Levi submodule. The restriction of $V$ to $\mathfrak d=[\mathfrak l,\mathfrak l]$ has infinitesimal character at $\lambda|_{\mathfrak h\cap\mathfrak d}$. The Levi center acts on $E_\eta\otimes V$ through $\eta+\lambda|_{\mathfrak z}$.
2. Specialize $z$ at this scalar central character and apply the semisimple tensor polynomial identity to the action of $\mathfrak d$ on $E_\eta\otimes V$. The specialized character evaluated at the restricted shifted weight agrees with $\chi^{\mathfrak l}_{\lambda+\mu_i}(z)$ for each basis index of the block. This follows from the Cartan specialization formula and the decomposition of a Cartan weight into its restrictions.
3. The inclusion of $E_\eta\otimes V$ into $E\otimes V$ intertwines the central operator and its polynomial evaluations. The block polynomial divides the stated full polynomial, so the full polynomial annihilates the image of each block. Tensors of the original basis vectors with vectors in $V$ span $E\otimes V$, which gives the result. $\square$

**Scope.** The identity is verified for arbitrary modules of the specified infinitesimal character over the actual reductive Levi. Its application to positive-degree vectors annihilated by the opposite nilradical is recorded in the Poincaré–Birkhoff–Witt grading theorem.
