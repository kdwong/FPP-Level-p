---
id: classical_fpp.result_3_1
title: Theorem 3.1 — Directional witnesses for unitary groups
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.external_unitary_statements
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 7, Theorem 3.1
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.UnitaryStandardTheorems
  - AlgebraicFPP.StandardExistence
  - ClassicalFPP.SectionThreeUnitary
  declarations:
  - ClassicalFPP.standardUnitaryTheorem31_direct
  - ClassicalFPP.unitary_realizations
  - ClassicalFPP.standardUnitaryTheorem31
---

# 3.1 — Directional witnesses for unitary groups

**Statement.** For the unitary data above the following assertions hold.

1. If $`X`$ is fundamental and consecutive entries of its decreasing infinitesimal character differ by more than one, every choice of lowest type admits a witness in one of the two directions.
2. A rectangle with centre in $`(\ell,h)`$ admits local witnesses in both directions.
3. Suppose a fundamental interval has constant first row, lowest weight $`\delta=(a^r\mid b_1^{s_1},\ldots,b_t^{s_t})`$ with $`b_1>\cdots>b_t`$, all contents at most $`\ell`$, and terminal block reaching $`h`$. Some $`\delta+e_1-f_{s_1+\cdots+s_j}`$, $`1\leq j\leq t`$, is a witness. The analogous assertion holds with the rows interchanged.

A parallelogram can be reversed in the datum of the same irreducible module exactly when all its paired exponents are nonzero.

**Proof.** The local signature calculation and the assembly of the chain are given together with [Theorem 3.2](../../../paper/03.md#L26) on pp. 8–13. The sign is tested relative to the chosen lowest type, so the direction of a local change must be retained when passing to the whole chain. The criterion for reversing a parallelogram is the orientation assertion on p. 8. $`\square`$

## Lean verification

For standard unitary coordinates the directional conclusions follow from the block and interval calculations. A standard realization exists for each pair of signatures of positive total dimension.

**Lean.** [`standardUnitaryTheorem31_direct`](../../../../../lean/AlgebraicFPP/UnitaryStandardTheorems.lean#L78) · [`unitary_realizations`](../../../../../lean/AlgebraicFPP/StandardExistence.lean#L23) · [`standardUnitaryTheorem31`](../../../../../lean/ClassicalFPP/SectionThreeUnitary.lean#L123)
