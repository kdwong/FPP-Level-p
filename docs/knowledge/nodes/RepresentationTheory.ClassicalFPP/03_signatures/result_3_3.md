---
id: classical_fpp.result_3_3
title: Lemma 3.3 — Separation of the signed spectrum
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_2
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 14, Lemma 3.3
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Lemma33
  - AlgebraicFPP.ChainTransfer
  - ClassicalFPP.SectionThreeSignatureTransfer
  declarations:
  - ClassicalFPP.ABPTV.UnitarySignatureContext.lemma33a
  - ClassicalFPP.ABPTV.UnitarySignatureContext.lemma33b
  - ClassicalFPP.UnitaryMatrixCoordinates.signed_spectral_separation_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.zero_chain_absolute_bound_of_bottom_layer_transfer
---

# 3.3 — Separation of the signed spectrum

**Statement.** In types B, C and D adjoin zero to the positive block contents and form maximal chains with successive distances at most one. Write $`C`$ for the chain through zero and $`S_I`$ for the signed spectrum of a union $`I`$ of positive blocks. Fix a gap $`(\ell,h)`$ of the absolute values with $`\ell\geq0`$. Say a type transfers if its bottom-layer image lies in $`X_{\leq\mathfrak p}`$. Assume Hypothesis 2.2. For $`I\ne C`$, if both directions transfer on every such chain, then $`S_I\subset[h,\infty)`$ or $`S_I\subset[-\ell,\ell]`$. On $`C`$, if the changes of [Theorem 3.2](../../../paper/03.md#L26) transfer for the blocks with upper endpoint greater than $`\ell`$, every positive block has spectrum in $`[-\ell,\ell]`$.

**Proof.** A separation in a fundamental signed spectrum gives a witness by [Theorem 3.1](../../../paper/03.md#L10), contradicting positivity after transfer. A block has positive mean equal to its content, excluding an entirely negative outer spectrum. On $`C`$ the first centre in the gap or the first block reaching its upper end gives one of the two boundary changes of [Theorem 3.2](../../../paper/03.md#L26). See pp. 14–15 for the order of the blocks. $`\square`$

## Lean verification

Both implications assume the transfers in the statement. The chain meeting zero starts at content at most one. The family calculations determine which changes transfer.

**Lean.** [`lemma33a`](../../../../../lean/AlgebraicFPP/Lemma33.lean#L36) · [`lemma33b`](../../../../../lean/AlgebraicFPP/ChainTransfer.lean#L36) · [`signed_spectral_separation_of_bottom_layer_transfer`](../../../../../lean/ClassicalFPP/SectionThreeSignatureTransfer.lean#L109) · [`zero_chain_absolute_bound_of_bottom_layer_transfer`](../../../../../lean/ClassicalFPP/SectionThreeSignatureTransfer.lean#L128)
