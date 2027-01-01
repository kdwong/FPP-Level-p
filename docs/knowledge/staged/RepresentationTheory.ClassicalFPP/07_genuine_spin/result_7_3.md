---
id: classical_fpp.result_7_3
title: Lemma 7.3 — The retained mixed-signature factor
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.result_6_1
- classical_fpp.result_7_2
- classical_fpp.spin_first_plane_bounds
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 50, Lemma 7.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSevenCases
  - ClassicalFPP.SectionSevenMovingPlane
  declarations:
  - ClassicalFPP.SectionSeven.lemma73
  - ClassicalFPP.SectionSeven.lemma73_ambient
---

# 7.3 — The retained mixed-signature factor

**Statement.** In [Proposition 7.2](../../../paper/07.md#L20) let $s$ be the length of the terminal string of halves in the odd row. Retain its sites $2t-1/2$, $1\leq t\leq s$, and the even-row sites $X_1<\cdots<X_r\leq2s+1/2$. Put $m=s-r$. The residual factor is $\mathrm{Spin}_0(2r,2s+1)$ with zero shift and lowest type
```math
U=V_\lambda\boxtimes S,\qquad \lambda=(l_i-1/2)_{i=1}^r,\qquad
2m+3\geq l_1\geq\cdots\geq l_r\geq2.
```
Here $S$ is the spin representation of $\mathrm{Spin}(2s+1)$. The real data are $D_{l_i}|\det|^{x_i}$ with prescribed orientations and $x_i\geq0$, and the spin representation of $\mathrm{Spin}(2m+1)$. Put $\gamma_i=(l_i-1)/2$ and $I=\{i:x_i\geq\gamma_i+h\}$. Under Hypothesis 2.2, $I$ is nonempty. If $j$ is the first index of degree $\min_{i\in I}l_i$, then $V_{\lambda+e_j}\boxtimes S$ gives a bottom-layer type at level $\mathfrak p$.

**Proof.** The retained pairs determine the plane degrees. A retained rectangle of content $1/2$ or the negative endpoint needed to avoid good range gives a moving plane. The two endpoint computations on pp. 50–52 exclude an obstruction to the increase. Apply the vector tensor rule on the even row and Clifford multiplication on the odd row. $\square$

## Lean verification

The argument requires nonemptiness of the moving set and dominance in the full ambient rows in addition to the first-plane inequalities.

[`lemma73`](../../../../../lean/ClassicalFPP/SectionSevenCases.lean#L101) · [`lemma73_ambient`](../../../../../lean/ClassicalFPP/SectionSevenMovingPlane.lean#L55)
