---
id: classical_fpp.result_5_3
title: Proposition 5.3 — The residual deformation (application to Theorem 1.1)
kind: proposition
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_9
- classical_fpp.result_3_10
- classical_fpp.result_3_12
- classical_fpp.result_5_2
- classical_fpp.symplectic_spectral_gap
- classical_fpp.section_five_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 34, Proposition 5.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveQuaternionicProposition53
  - AlgebraicFPP.Symplectic.QuaternionicProposition53Real
  - ClassicalFPP.SectionFiveQuaternionicProposition53Transfer
  - AlgebraicFPP.QuaternionicSymplecticTheorem
  declarations:
  - ClassicalFPP.SectionFive.quaternionic_proposition53_deformation
  - ClassicalFPP.SectionFive.proposition53_real_parameter
  - ClassicalFPP.SectionFive.quaternionic_proposition53_first_level
  - ClassicalFPP.SectionFive.theorem11_quaternionic
---

# 5.3 — The residual deformation

**Statement in the manuscript.** Keep the data of [Proposition 5.2](../../../paper/05.md#L21). Suppose $`x_j\geq0`$, $`m\leq\ell`$, and $`\varnothing\ne I\subset\{i:\lambda_i\in\{0,1\}\}`$. Assume
```math
\begin{aligned}
x_j+(\lambda_j+1)/2&\leq\ell &&(j\notin I),\\
x_i&>\ell+3/2 &&(i\in I,\ \lambda_i=0),\\
x_i&>\max(\ell,1/2) &&(i\in I,\ \lambda_i=1).
\end{aligned}
```
The deformation $`x_i(v)=x_i+v\mathbf1_I(i)`$, $`v\geq0`$, satisfies [Theorem 3.12](../../../paper/03.md#L142) for a bottom-layer type at level $`\mathfrak p`$.

**Proof.** Increase the first entry of the zero first row. If a moving entry has degree one, lower the last one in the second row. Otherwise raise the first zero there. These changes are dominant and occur by the two minuscule tensor rules. The primitive exterior tensors on p. 35 detect the projection. The rank-one calculations on pp. 35–37 bound every moving transition by the given strict inequalities. $`\square`$

## Application in Lean

The deformation uses the strict inequalities on the moving exponents and the bound for every fixed index, including degrees zero and one. The real-parameter theorem applies the transfer to the original representation.

**Assumptions.** [7(b)](../../../paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(b)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators)

**Lean.** [`quaternionic_proposition53_deformation`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicProposition53.lean#L44) · [`proposition53_real_parameter`](../../../../../lean/AlgebraicFPP/Symplectic/QuaternionicProposition53Real.lean#L56) · [`quaternionic_proposition53_first_level`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicProposition53Transfer.lean#L41) · [`theorem11_quaternionic`](../../../../../lean/AlgebraicFPP/QuaternionicSymplecticTheorem.lean#L35)
