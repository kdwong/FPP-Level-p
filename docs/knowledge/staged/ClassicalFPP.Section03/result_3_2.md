---
id: classical_fpp.result_3_2
title: External theorem 3.2 — Parallelogram and boundary witnesses
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_1
- classical_fpp.external_unitary_statements
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 4, External theorem 3.2
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Section 3 of the manuscript verifies both inward exponent conditions and the exact exterior endpoint.
    The Lean statement includes the prescribed-direction form used when an orthogonal boundary fixes the raised
    row.
---

# Parallelogram and boundary witnesses

**Statement.** For a parallelogram with lowest weight $\delta=((a+1)^r\mid a^r)$ and paired exponents $x_i\geq0$, the inward type $((a+1)^{r-1},a\mid a+1,a^{r-1})$ has a negative vector relative to $\delta$ if all $x_i>1/2$, or if some nonempty set $H$ satisfies $x_i>1$ for $i\in H$ and $x_i-x_j>1$ for $i\in H,j\notin H$. For a fundamental chain avoiding a gap of width greater than one, an interior center gives a witness on that or a neighboring block centered in the gap. If all centers are at most $\ell$ and some block reaches $h$, a witness lies on a semi-spherical subchain beginning at a reaching block and extending toward larger contents. Lower the last entry of the reaching block in the other row and raise the first entry of the constant row. The direction may be prescribed at a reaching block when its smaller-content boundary in the lowered row is strict.

**Proof plan.**

1. Check the factors on the inward comparisons. In odd rank one the inward scalar is $-1$, including at the outward zero $x=1$. The separated exponent condition is an exterior gap on a single block.
2. In the exterior case, evaluate the leading term of the compact action on the specified neighbor using a moving pair at the last position in the lowered row. Use the constant rank of the intertwining operator on this type and the strict boundary inequalities.

**Verification required.** Section 3 of the manuscript verifies both inward exponent conditions and the exact exterior endpoint. The Lean statement includes the prescribed-direction form used when an orthogonal boundary fixes the raised row.

**Existing declarations.** `ClassicalFPP.StandardUnitaryTheorem32Statement`.

**Direct dependencies.** [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.external_unitary_statements|The propositions for the external unitary signature theorems]].

[Paper, p. 4](../../../../paper/FPP_Classical_Revised.pdf#page=4) · [TeX source, line 222](../../../../paper/FPP_Classical_Revised.tex#L222).
