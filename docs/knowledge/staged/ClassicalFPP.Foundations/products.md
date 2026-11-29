---
id: classical_fpp.products
title: Irreducible modules and signatures on products
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.forms
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 38–39
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: One moves a single factor by a first noncompact type. The other factors supply fixed nonisotropic vectors
    on their lowest types.
---

# Irreducible modules and signatures on products

**Statement.** An irreducible admissible Harish–Chandra module for a finite direct product is an external tensor product of irreducibles. If it is Hermitian each factor is Hermitian and its form is a real multiple of the product form. Compact types and their multiplicities factor, and the squared lowest-type norm is additive with positive factor weights.

**Proof plan.**

1. Use admissibility and the isotypic decomposition to establish the external-product classification and its uniqueness. Apply Hermitian duality factorwise. Identify the noncompact tangent representation with the sum of the factor tangent representations. Verify cohomological induction with one parabolic factor and the other full factors.

**Verification required.** One moves a single factor by a first noncompact type. The other factors supply fixed nonisotropic vectors on their lowest types.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.product_externalTensor`. The Lean proof is outstanding.
