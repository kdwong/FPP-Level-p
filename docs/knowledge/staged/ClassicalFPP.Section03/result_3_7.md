---
id: classical_fpp.result_3_7
title: Lemma 3.7 — The multiplicity-one transition scalar
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_6
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 10, Lemma 3.7
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Regularity and injectivity at an evaluation parameter must be checked for that parameter.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeTransition
  - ClassicalFPP.CompactTransition
  declarations:
  - ClassicalFPP.SectionThree.transition_of_projected_actions
  - ClassicalFPP.compact_transition_meromorphic
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The multiplicity-one transition scalar

**Statement.** Suppose $U,\tau$ have multiplicity one, the inducing Lie-algebra term vanishes on the projected summand, and the constant and parameter parts of the compact action there are $\kappa\Phi$ and $u\Phi$ with $\Phi\ne0$. The opposite-parabolic operator normalized on $U$ has meromorphic scalar $(u-\kappa)/(u+\kappa)$ on $\tau$, up to the fixed sign of the Weyl identification.

**Proof.**

1. With the Weyl identification fixed, intertwining the two projected actions gives $$a_\tau(u)(u+\kappa)\Phi=(u-\kappa)\Phi,\qquad a_\tau(u)=\frac{u-\kappa}{u+\kappa}.$$ Cancel $\Phi\ne0$ at regular parameters and use meromorphic continuation. $\square$

**Scope.** Regularity and injectivity at an evaluation parameter must be checked for that parameter.

**Direct dependencies.** [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 10](../../../../paper/FPP_Classical_Revised.pdf#page=10) · [TeX source, line 434](../../../../paper/FPP_Classical_Revised.tex#L434).
