---
id: classical_fpp.result_3_9
title: Lemma 3.9 — The compact Casimir difference
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_7
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 17, Lemma 3.9
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Lemma39
  - ClassicalFPP.SectionThreeCasimir
  - ClassicalFPP.CompactCasimirTransition
  declarations:
  - ClassicalFPP.SectionThree.lemma39
  - ClassicalFPP.SectionThree.connection_laplacian_product_rule
  - ClassicalFPP.compact_casimir_transition_constant
---

# 3.9 — The compact Casimir difference

**Statement.** Suppose the compact Casimir differs from the connection Laplacian by a scalar. Let $`c_\eta`$ be its eigenvalue on $`V_\eta`$ and $`M_f`$ multiplication by $`f`$. If the projected action from $`U`$ to $`\tau`$ is $`-b\nabla_{\mathrm{grad}\, f}+(u+\rho_0)M_f`$, with $`b\Delta f=2\rho_0 f`$ and $`P_\tau M_f|_U\ne0`$, then $`\kappa=b(c_\tau-c_U)/2`$.

**Proof.** Apply the product rule for the connection Laplacian to $`fw`$ and project to $`\tau`$. The scalar difference cancels in the commutator, while the term involving $`\Delta f`$ accounts for $`\rho_0M_f`$. $`\square`$

## Lean verification

The calculation uses the assumed relation between the compact Casimir and the connection Laplacian.

**Lean.** [`lemma39`](../../../../../lean/AlgebraicFPP/Lemma39.lean#L14) · [`connection_laplacian_product_rule`](../../../../../lean/ClassicalFPP/SectionThreeCasimir.lean#L14) · [`compact_casimir_transition_constant`](../../../../../lean/ClassicalFPP/CompactCasimirTransition.lean#L37)
