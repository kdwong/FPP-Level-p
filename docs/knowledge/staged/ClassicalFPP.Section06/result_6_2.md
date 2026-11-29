---
id: classical_fpp.result_6_2
title: Lemma 6.2 — The real character lines above a symplectic gap
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_6_1
- classical_fpp.result_3_3
- classical_fpp.result_3_5
- classical_fpp.result_3_6
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 14–15, Lemma 6.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Distinguish the auxiliary zero exponents of the folded diagram from the actual zero-block real exponents
    of the given module.
---

# The real character lines above a symplectic gap

**Statement.** Let $(\ell,h)$ be a consecutive absolute spectral gap of length greater than one, with zero adjoined for the type C terminal inequality. Suppose the split symplectic module has no proper weakly good realization and is positive through the first noncompact level. In the content chain through zero every positive block has all absolute spectral coordinates at most $\ell$, and at least one zero-block exponent is at least $h$.

**Proof plan.**

1. Subtract neighboring site counts to obtain $\mu_i-\mu_{i+1}\ge c_i-c_{i+1}-1$ for the signed contents. At the fold use $\max(0,d(B))\le\max(0,B-1)$. A content gap greater than one therefore gives strict outer inequalities.
2. Extend the folded unitary diagram by the nonpositive raw contents with exponent zero. For an in-gap center or an upper crossing, use [[node:classical_fpp.result_3_3|Proposition 3.3]] and the allowable direction in [[node:classical_fpp.result_6_1|Lemma 6.1]]. Apply [[node:classical_fpp.result_3_5|Lemma 3.5]] to the chain through zero.
3. If all zero-block exponents were low, [[node:classical_fpp.result_3_6|Lemma 3.6]] would place an initial upper unitary segment in good range. A double root on this segment makes the parabolic proper. This realization of the selected module is weakly good and contradicts the exclusion.

**Verification required.** Distinguish the auxiliary zero exponents of the folded diagram from the actual zero-block real exponents of the given module.

**Direct dependencies.** [[node:classical_fpp.result_6_1|Lemma 6.1]], [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.splitSymplectic_gap_forces_highZeroExponent`. The Lean proof is outstanding.

Manuscript pp. 14–15. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-2).
