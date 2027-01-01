---
id: classical_fpp.result_4_8
title: Lemma 4.8 — The symplectic end
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_8
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 29, Lemma 4.8
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SplitSymplecticEndOriginalKnappStein
  - ClassicalFPP.SplitSymplecticEndRankZeroOriginalSeries
  - ClassicalFPP.SplitSymplecticEndCasimir
  declarations:
  - ClassicalFPP.SplitSymplecticEnd.symplectic_end_original_knappStein_transition
  - ClassicalFPP.SplitSymplecticEnd.realEndRankZero_weightTwo_scalar_of_normalized_intertwiner
  - ClassicalFPP.SplitSymplecticEnd.endComponent_transition_constant
---

# 4.8 — The symplectic end

**Statement.** For induction of $`\mathrm{sgn}^{A-1}|\cdot|^x\boxtimes H_m`$ to $`\mathrm{Sp}(2m+2,\mathbb R)`$ the transition $`(A^m,A-1)\to(A+1,A^m)`$ has constant $`\kappa=A=m+1`$.

**Proof.** Evaluate the highest-weight component of the compact action at the identity as on p. 29. The constant term is $`A`$ times the parameter coefficient. Apply [Lemma 3.7](../../../paper/03.md#L90), using [Remark 3.8](../../../paper/03.md#L100) when $`m=0`$. $`\square`$

## Lean verification

The transition is calculated for the normalized end operator on the prescribed degrees. At rank zero the separate calculation gives the weight-two scalar.

For $`m>0`$, let $`F_m(x)`$ be the scalar of the normalized end operator in the compact embeddings fixed by evaluation at the identity. The manuscript uses the negative of the target embedding. For $`m=0`$, let $`F_0(x)`$ be the scalar on the weight-two line. At regular parameters with nonzero denominators one has
```math
-F_m(x)=\frac{x-(m+1)}{x+(m+1)}\quad(m>0),\qquad F_0(x)=\frac{1-x}{1+x}.
```

**Assumptions.** [8(a)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators)

**Lean.** [`symplectic_end_original_knappStein_transition`](../../../../../lean/ClassicalFPP/SplitSymplecticEndOriginalKnappStein.lean#L28) · [`realEndRankZero_weightTwo_scalar_of_normalized_intertwiner`](../../../../../lean/ClassicalFPP/SplitSymplecticEndRankZeroOriginalSeries.lean#L94) · [`endComponent_transition_constant`](../../../../../lean/ClassicalFPP/SplitSymplecticEndCasimir.lean#L104)
