---
id: classical_fpp.result_3_6
title: Lemma 3.6 — A separated segment gives good-range induction
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.roots
- classical_fpp.cohom
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 9, Lemma 3.6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The strict inequalities imply the weakly good inequalities for this same realization of the selected constituent.
    Properness additionally requires an actual root in the nilradical, including when the proposed residual complement
    is empty.
---

# A separated segment gives good-range induction

**Statement.** Suppose a nonempty initial segment $I$ of positive blocks has all signed coordinates at least $h>0$ and every remaining absolute coordinate is at most $\ell<h$. The parabolic whose Levi has a unitary factor on $I$ and the residual complement has a good-range realization of the selected constituent. This parabolic is proper if its nilradical is nonzero.

**Proof plan.**

1. Enumerate the roots outside the Levi. For $i\in I$, $j\notin I$, the pairings $\lambda_i\pm\lambda_j$ are at least $h-\ell$. For distinct $i,j\in I$, the sum pairing is at least $2h$. In type B the end pairing is $2\lambda_i$, and in type C it is $\lambda_i$.
2. Identify these coordinates with the shifted inducing infinitesimal character. Apply induction in stages and good-range irreducibility, using the prescribed lowest type to identify the nonzero output with $X$.

**Verification required.** The strict inequalities imply the weakly good inequalities for this same realization of the selected constituent. Properness additionally requires an actual root in the nilradical, including when the proposed residual complement is empty.

**Direct dependencies.** [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.initial_high_segment_good_range`. The Lean proof is outstanding.

Manuscript pp. 9. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-6).
