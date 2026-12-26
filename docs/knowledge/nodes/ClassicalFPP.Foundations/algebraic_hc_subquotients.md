---
id: classical_fpp.algebraic_hc_subquotients
title: Finiteness of algebraic Harish–Chandra subquotients
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_pair_subquotients
- classical_fpp.rational_compact_multiplicity
source:
  spans:
  - artifact: proof-classicalfpp-harishchandrasubquotients
    locator: line 170, ClassicalFPP.HarishChandraAction.cokernel
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HarishChandraSubquotients
  - SharedGK.Multiplicities
  declarations:
  - ClassicalFPP.RationalComodule.IsLinearlyReductive
  - ClassicalFPP.RationalComodule.postcompose_surjective
  - ClassicalFPP.GKModule.envelopingLinearMap
  - ClassicalFPP.GKModule.StableSubmodule.exact_inclusion_projection
  - ClassicalFPP.GKModule.exact_kernel
  - ClassicalFPP.GKModule.exact_cokernel
  - ClassicalFPP.HarishChandraAction.submodule
  - ClassicalFPP.HarishChandraAction.kernel
  - ClassicalFPP.HarishChandraAction.image
  - ClassicalFPP.HarishChandraAction.quotient
  - ClassicalFPP.HarishChandraAction.cokernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of algebraic Harish–Chandra subquotients

**Statement.** A submodule of an algebraic Harish–Chandra module is a Harish–Chandra module. In particular kernels and images inherit the two finiteness properties. If the compact algebraic group is linearly reductive, quotients and cokernels inherit the same properties. Here linear reductivity means that rational surjections with finite-dimensional source admit rational sections.

**Proof plan.**

1. An equivariant inclusion injects each compact multiplicity space, and left Noetherianity of $U(\mathfrak g)$ gives finite generation. For quotients, finite generation follows from surjectivity. A basis of a compact type has finitely many lifts, contained in a finite-dimensional rational submodule. A rational section on its image gives surjectivity on multiplicity spaces.

**Scope.** The proof uses the full compact coordinate algebra, including components. The application of linear reductivity to particular compact forms is a separate assertion.
