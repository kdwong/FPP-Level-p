---
id: classical_fpp.result_6_4
title: Proposition 6.4 — A moving sign character in the split symplectic residual factor
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_6_2
- classical_fpp.result_6_3
- classical_fpp.result_2_6
- classical_fpp.result_2_8
- classical_fpp.bottom
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 16–17, Proposition 6.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The projected action must remain nonzero for a sum of moving axes. Verify the multiplicity-one source,
    the ambient two-box removal, and injectivity on every local copy at singular parameter values.
---

# A moving sign character in the split symplectic residual factor

**Statement.** In the central residual factor of §6.2 write its chosen lowest weight as $\mu^0=(1^{s+j},0^b,(-1)^s)$, after duality if necessary. Let $E$ be the character lines of exponent at least $h$ in [[node:classical_fpp.result_6_2|Lemma 6.2]]. If $E$ contains a sign line, the ambient first level is indefinite.

**Proof plan.**

1. Remove the exterior shift $b_0=P-Q$, where $P,Q$ count signed contents greater than $1/2$ and less than $-1/2$. Prove the outer inequalities (6.3). There are $s$ planes of degree two, $j$ sign lines, and $b$ trivial lines. Retain their actual assignments to the exponents.
2. Take $\tau_-=(1^{s+j-1},0^b,(-1)^{s+1})$. Realize the twisted dual lowest type as the Cartan component of $\bigwedge^{s+b}V_0\otimes\bigwedge^sV_0$. Wedge one vector into each column and symmetrize the two choices. On the nested extremal wedges, distinct moving sign axes give independent nonzero exterior monomials. Pieri identifies the resulting target.
3. A two-line exchange sees degrees at most two, a plane exchange sees degree two, and an end sees zero or $\pm1$. Moving--fixed differences and sums exceed the relevant thresholds since $x\ge h>\ell+1$ and $|t|+1/2\le\ell$ on a fixed plane. The selected tempered constituent stays fixed. Apply [[node:classical_fpp.result_2_8|Theorem 2.8]] and restore the exterior shift.

**Verification required.** The projected action must remain nonzero for a sum of moving axes. Verify the multiplicity-one source, the ambient two-box removal, and injectivity on every local copy at singular parameter values.

**Direct dependencies.** [[node:classical_fpp.result_6_2|Lemma 6.2]], [[node:classical_fpp.result_6_3|Lemma 6.3]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.splitSymplectic_movingSign_firstLevel_negative`. The Lean proof is outstanding.

Manuscript pp. 16–17. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-4).
