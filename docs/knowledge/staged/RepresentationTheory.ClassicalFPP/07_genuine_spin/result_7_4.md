---
id: classical_fpp.result_7_4
title: Lemma 7.4 — Plane exchange and the isotropic two-plane end
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_9
- classical_fpp.spin_genuine_norms
- classical_fpp.spin_inducing_circle
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 52, Lemma 7.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinCompactTransition
  declarations:
  - ClassicalFPP.SpinClifford.evaluationFibreEquiv
---

# 7.4 — Plane exchange and the isotropic two-plane end

**Statement.** For $L\geq K\geq2$, the exchange of $D_L|\det|^x$ and $D_K|\det|^y$ has transition
```math
(L,K)\longrightarrow(L+1,K-1),\qquad u=x-y,\qquad\kappa=(L-K+2)/2.
```
Negating the second coordinates gives the other orientation. The two normalized operators are inverse on the lowest local type for every real $u$. For the isotropic two-plane parabolic in $\mathrm{Spin}_0(2,2b+1)$, $2\leq k\leq2b+1$, the transition $(k-1/2,S)\to(k+1/2,S)$ has $u=x$ and $\kappa=k/2$.

**Proof.** Compute the two compact Casimir differences on the fixed circle weights. The projected coefficient is nonzero in the specified spin summands. Apply [Lemma 3.9](../../../paper/03.md#L112) and [Lemma 3.7](../../../paper/03.md#L90). The normalization on the lowest type and the two orientation calculations are on pp. 52–54. $\square$

## Lean verification

The transition constants and the inverse identity on the lowest type have distinct roles at an equality of parameters.

[`evaluationFibreEquiv`](../../../../../lean/ClassicalFPP/SpinCompactTransition.lean#L19)
