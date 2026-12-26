---
id: classical_fpp.result_3_2
title: External theorem 3.2 — Parallelogram and boundary witnesses
kind: theorem
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.external_unitary_statements
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 4, External theorem 3.2
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The proof assumes the bottom-layer comparison, compact highest-weight theory and the normalized
    induction and rank-one formulas on the selected tempered summand. Both exponent alternatives and the prescribed
    exterior direction are proved.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeUnitary
  declarations:
  - ClassicalFPP.standardUnitaryTheorem32
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Parallelogram and boundary witnesses

**Statement.** For a parallelogram with lowest weight $\delta=((a+1)^r\mid a^r)$ and paired exponents $x_i\geq0$, the inward type $((a+1)^{r-1},a\mid a+1,a^{r-1})$ has a negative vector relative to $\delta$ if all $x_i>1/2$, or if some nonempty set $H$ satisfies $x_i>1$ for $i\in H$ and $x_i-x_j>1$ for $i\in H,j\notin H$. For a fundamental chain avoiding a gap of width greater than one, an interior center gives a witness on that or a neighboring block centered in the gap. If all centers are at most $\ell$ and some block reaches $h$, a witness lies on a semi-spherical subchain beginning at a reaching block and extending toward larger contents. Lower the last entry of the reaching block in the other row and raise the first entry of the constant row. The direction may be prescribed at a reaching block when its smaller-content boundary in the lowered row is strict.

**Proof.**

1. For an interior center all paired exponents exceed $1/2$. If both shifts at a rectangle fail, equality occurs at both adjacent boundaries, each within $1/2$. One adjacent center lies inside the gap and its inward shift is strict.
2. In the exterior case extend along the constant raised row and take the largest reaching content in that interval. The opposite entry is twice the content minus the constant entry, so the prescribed strict lower boundary persists. The separated exponent condition for a parallelogram gives this case by taking the maximum stationary and minimum moving exponents, unless all pairs move.
3. The compact weight bounds allow only the two lowest exchange differences. Verify the rank-one inequalities. Evaluation on the last moving axis gives a nonzero projected coefficient $w$. The quadratic term is $-t^2\|w\|^2$. Injectivity of the complementary factors makes the rank constant, so a negative vector persists at zero. Apply Theorem 2.3 and Pieri's rule. $\square$

**Scope.** The proof assumes the bottom-layer comparison, compact highest-weight theory and the normalized induction and rank-one formulas on the selected tempered summand. Both exponent alternatives and the prescribed exterior direction are proved.

**Existing declarations.** `ClassicalFPP.StandardUnitaryTheorem32Statement`, `ClassicalFPP.standardUnitaryTheorem32`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.result_2_3|Theorem 2.3]], [[node:classical_fpp.external_unitary_statements|The propositions for the external unitary signature theorems]].

[Paper, p. 4](../../../../paper/FPP_Classical_Revised.pdf#page=4) · [TeX source, line 222](../../../../paper/FPP_Classical_Revised.tex#L222).
