---
id: classical_fpp.result_3_2
title: Theorem 3.2 — Parallelograms and admissible boundary changes
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.external_unitary_statements
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 8, Theorem 3.2
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.UnitaryStandardTheorems
  - AlgebraicFPP.StandardExistence
  - ClassicalFPP.SectionThreeUnitary
  declarations:
  - ClassicalFPP.standardUnitaryTheorem32_direct
  - ClassicalFPP.unitary_realizations
  - ClassicalFPP.standardUnitaryTheorem32
---

# 3.2 — Parallelograms and admissible boundary changes

**Statement.** On a single parallelogram for $`U(r,r)`$ put
```math
\delta=((a+1)^r\mid a^r),\qquad
\tau=((a+1)^{r-1},a\mid a+1,a^{r-1}).
```
Then $`\tau`$ is a witness if every $`x_i>1/2`$, or if some nonempty set $`H`$ satisfies $`x_i>1`$ and $`x_i-x_j>1`$ for all $`i\in H`$, $`j\notin H`$, with the first inequality imposed even if the complement is empty.

In a fundamental chain avoiding $`(\ell,h)`$, a centre in that interval gives a witness on its block or an adjacent block with centre there. If all centres are at most $`\ell`$ and a block reaches $`h`$, one can raise the first entry of a constant row and lower the last entry of the other row in the terminal block of a semi-spherical interval. At a prescribed block reaching $`h`$, a row strict at the smaller-content boundary can be chosen for the decrease. The interval lies in the string of equal entries of the other row towards larger contents. Both changed ends satisfy their respective strict boundary inequalities, with no condition at a missing boundary.

**Proof.** The two exponent alternatives give the inward change by the normalized intertwiner calculations on pp. 8–11. For the boundary assertion extend the constant row towards larger contents and use the endpoint with strict boundary in the other row. The case distinction and the transfer via [Theorem 2.3](../../../paper/02.md#L35) are on pp. 11–13. The example on pp. 13–14 has signature $`(1,1)`$, so existence of a negative vector does not force negative definiteness. $`\square`$

## Lean verification

The proof in standard unitary coordinates treats the inward change and the prescribed exterior direction. No separate hypothesis giving the directional signs is needed.

**Lean.** [`standardUnitaryTheorem32_direct`](../../../../../lean/AlgebraicFPP/UnitaryStandardTheorems.lean#L82) · [`unitary_realizations`](../../../../../lean/AlgebraicFPP/StandardExistence.lean#L23) · [`standardUnitaryTheorem32`](../../../../../lean/ClassicalFPP/SectionThreeUnitary.lean#L130)
