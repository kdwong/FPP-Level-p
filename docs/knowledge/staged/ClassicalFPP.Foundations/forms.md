---
id: classical_fpp.forms
title: Invariant Hermitian forms and their restrictions
kind: lemma
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact_real_points
- classical_fpp.hc_module_def
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.orthogonal_hermitian_restriction
- classical_fpp.compact_positive_forms
- classical_fpp.rational_isotypic_nondegeneracy
- classical_fpp.harish_chandra_radical
- classical_fpp.admissible_schur
- classical_fpp.invariant_form_uniqueness
- classical_fpp.first_level_form_restriction
- classical_fpp.parameter_haar_duality
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1 and the normalization in Hypothesis 2.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: ABPTV supplies the invariance predicate. Prove the restriction and uniqueness statements for the modules
    of this preprint.
---

# Invariant Hermitian forms and their restrictions

**Statement.** A Hermitian form $H$ is invariant if $K_0$ acts by isometries and $H(\pi(Y)u,v)+H(u,\pi(Y)v)=0$ for $Y\in\mathfrak g_0$. If $H$ is nondegenerate then inequivalent compact types are orthogonal and $H$ is nondegenerate on every full isotypic space.

**Proof plan.**

1. Use a positive compact form on each $V_\tau$. Schur's lemma identifies the Gram form on an isotypic space with a form on its multiplicity space tensored with the positive compact form. Orthogonality and the isotypic decomposition give nondegeneracy. On an irreducible Harish–Chandra module prove uniqueness of an invariant nonzero Hermitian form up to a nonzero real scalar, using the admissible Schur lemma.

**Verification required.** Lean proves positive compact forms, Schur orthogonality, nondegeneracy on arbitrary sums of full rational isotypic spaces, and uniqueness of nonzero invariant Harish–Chandra forms up to a nonzero real scalar. It also proves positivity after one real rescaling on a first noncompact level without opposite signs. For compact subgroups of the original spectrum-point group, continuity and positive invariant forms are now checked. The common compact Haar form for normalized induction from arbitrary algebraic Levi fibres is also checked, including opposite-parameter infinitesimal adjointness under the stated geometric hypotheses and separation for a positive inducing form. The individual classical coordinate presentations and real-coordinate separation remain outstanding.

**Direct dependencies.** [[node:classical_fpp.hc_module_def|Rational Harish–Chandra modules and invariant forms]], [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]].

Checked restriction theorem · `ClassicalFPP.CompactType.isotypic_nondegenerate_of_compactPoints`. Checked uniqueness theorem · `ClassicalFPP.HarishChandraAction.InvariantHermitianForm.exists_nonzero_real_scalar`. The concrete compact-point hypotheses remain outstanding.

Proposed declaration · `ClassicalFPP.compact_isotypic_nondegenerate`.
