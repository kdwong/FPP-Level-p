---
id: classical_fpp.result_3_3
title: Lemma 3.3 — Separation of the signed spectrum
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_2
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 9, Lemma 3.3
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The manuscript lemma assumes transfer. The Lean proof verifies spectral separation from the specified
    bottom-layer comparisons, Hypothesis 2.2, and the statements of Theorems 3.1 and 3.2. Each application
    supplies the comparisons on its chosen types.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeSignatureTransfer
  declarations:
  - ClassicalFPP.UnitaryMatrixCoordinates.signed_spectral_separation_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.zero_chain_absolute_bound_of_bottom_layer_transfer
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Separation of the signed spectrum

**Statement.** Adjoin zero to the positive contents and let $C$ be the chain containing zero, with steps at most one. Fix an absolute gap $(\ell,h)$ of width greater than one. Under [[node:classical_fpp.result_2_2|Hypothesis 2.2]], if both unitary directions transfer on each chain $I\ne C$, its signed spectrum $S_I$ satisfies $$S_I\subset[h,\infty)\qquad\text{or}\qquad S_I\subset[-\ell,\ell].$$ On $C$ suppose the two boundary witnesses of [[node:classical_fpp.result_3_2|Theorem 3.2]] transfer, except on blocks whose upper endpoints are at most $\ell$. Then every positive block in $C$ has absolute spectrum at most $\ell$.

**Proof.**

1. A change of spectral component on $I$ gives a signed gap and a transferred negative type. The means of its positive blocks exclude the all-negative component.
2. Exclude centers in the gap, then follow the chain from zero to bound every center by $\ell$. The second boundary witness excludes a higher endpoint. Use $|\gamma-x|\leq\gamma+x$ for nonnegative $\gamma,x$. $\square$

**Scope.** The manuscript lemma assumes transfer. The Lean proof verifies spectral separation from the specified bottom-layer comparisons, [[node:classical_fpp.result_2_2|Hypothesis 2.2]], and the statements of Theorems 3.1 and 3.2. Each application supplies the comparisons on its chosen types.

**Existing declarations.** `ClassicalFPP.UnitaryMatrixCoordinates.signed_spectral_separation_of_bottom_layer_transfer`, `ClassicalFPP.UnitaryMatrixCoordinates.zero_chain_absolute_bound_of_bottom_layer_transfer`.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Hypothesis 2.2]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 9](../../../../paper/FPP_Classical_Revised.pdf#page=9) · [TeX source, line 358](../../../../paper/FPP_Classical_Revised.tex#L358).
