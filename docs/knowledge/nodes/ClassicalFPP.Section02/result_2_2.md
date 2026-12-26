---
id: classical_fpp.result_2_2
title: Hypothesis 2.2 — Normalization of the invariant form
kind: definition
status: formalized
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.result_2_1
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Hypothesis 2.2
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Positivity of the chosen invariant form on the first noncompact level.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalFirstLevel
  declarations:
  - ClassicalFPP.HarishChandraAction.InvariantHermitianForm.PositiveOnFirstNoncompactLevel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Normalization of the invariant form

**Hypothesis.** Let $h$ be the invariant Hermitian form on $X$, and let $X_{\leq\mathfrak p}$ be the first noncompact level of [[node:classical_fpp.result_2_1|Definition 2.1]]. Assume $$h(v,v)>0\qquad(0\ne v\in X_{\leq\mathfrak p}).$$

**Lean statement.**

~~~lean
def InvariantHermitianForm.PositiveOnFirstNoncompactLevel {X : HarishChandraAction P V}
    (H : X.InvariantHermitianForm) (D : CompactWeightData P) : Prop :=
  ∀ v ∈ X.firstNoncompactLevel D, v ≠ 0 → 0 < (H.toForm v v).re
~~~

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]].

[Paper, p. 3](../../../../paper/FPP_Classical_Revised.pdf#page=3) · [TeX source, line 138](../../../../paper/FPP_Classical_Revised.tex#L138).
