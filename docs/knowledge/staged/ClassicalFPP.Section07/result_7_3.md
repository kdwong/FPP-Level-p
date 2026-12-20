---
id: classical_fpp.result_7_3
title: Lemma 7.3 — The exceptional spin datum and the ambient detecting type
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.result_6_1
- classical_fpp.result_7_2
- classical_fpp.spin_first_plane_bounds
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 25, Lemma 7.3
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Identify the half-integral lowest and detecting weights on the same spin Levi with its prescribed
    orientation.
---

# The exceptional spin datum and the ambient detecting type

**Statement.** In the mixed-parity genuine case left by [[node:classical_fpp.result_7_2|Proposition 7.2]], let $s$ be the length of the terminal odd-row string of entries $1/2$. Retain its sites $Y_t=2t-1/2$ ($1\leq t\leq s$) and the even sites $X_1<\cdots<X_r\leq2s+1/2$; put $m=s-r$. The residual factor is $\mathrm{Spin}_0(2r,2s+1)$ with zero shift and lowest type $V_\lambda\boxtimes S$, where $S$ is odd spin, $\lambda_i=l_i-1/2$, and $2m+3\geq l_1\geq\cdots\geq l_r\geq2$. Its factors are $D_{l_i}|\det|^{x_i}$, $x_i\geq0$, and the spin module of $\mathrm{Spin}(2m+1)$. Under the positivity and exclusion hypotheses of [[node:classical_fpp.result_7_2|Proposition 7.2]], $I=\{i:x_i\geq(l_i-1)/2+h\}$ is nonempty. Put $k_0=\min_{i\in I}l_i$ and let $j$ be the first index of degree $k_0$. Then $V_{\lambda+e_j}\boxtimes S$ is ambient bottom layer and occurs at level $\mathfrak p$.

**Proof plan.**

1. Count paired sites and the unmatched contents $1,\ldots,m$, check the exterior shift, and identify the plane degrees.
2. Either a retained content-$1/2$ rectangle supplies a moving plane, or a negative endpoint is required by the good-range inequalities. Exclude the possibility that every negative endpoint is exterior.
3. An obstruction to increasing the even row forces $X_r=2s-1/2$ or $2s+1/2$. For each endpoint produce the admissible unitary witness on its chain. Apply the minuscule rule and odd Clifford multiplication.

**Verification required.** Identify the half-integral lowest and detecting weights on the same spin Levi with its prescribed orientation.

**Direct dependencies.** [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.result_6_1|Lemma 6.1]], [[node:classical_fpp.result_7_2|Proposition 7.2]], [[node:classical_fpp.spin_first_plane_bounds|The first compact plane spectrum and inducing-fibre detection]].

[Paper, p. 25](../../../../paper/FPP_Classical_Revised.pdf#page=25) · [TeX source, line 1374](../../../../paper/FPP_Classical_Revised.tex#L1374).
