---
id: classical_fpp.result_3_9
title: Lemma 3.9 — The Casimir difference
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_3_7
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 10, Lemma 3.9
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The connection-Laplacian product rule and the Casimir transition constant are proved from the displayed
    action, the two Casimir eigenvalue identities, and the nonzero projected multiplication. These are the
    geometric and representation hypotheses of the lemma.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeCasimir
  - ClassicalFPP.CompactCasimirTransition
  declarations:
  - ClassicalFPP.SectionThree.connection_laplacian_product_rule
  - ClassicalFPP.compact_casimir_transition_constant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Casimir difference

**Statement.** Let $C$ be the compact Casimir, equal to the connection Laplacian up to a scalar on the inducing fiber. Suppose the projected action is $-b\nabla_{\operatorname{grad}f}+(u+\rho_0)M_f$, where $b\Delta f=2\rho_0 f$ and $M_f$ denotes multiplication by $f$. If $P_\tau M_f|_U\ne0$, then the transition constant is $b(c_\tau-c_U)/2$, where $c_U,c_\tau$ are the Casimir eigenvalues.

**Proof.**

1. The identity $[C,M_f]=M_{\Delta f}-2\nabla_{\operatorname{grad}f}$ gives $$P_\tau d\pi_u|_U=\left(u+\tfrac b2(c_\tau-c_U)\right)P_\tau M_f|_U.$$ The hypothesis $P_\tau M_f|_U\ne0$ identifies $\kappa$. $\square$

**Scope.** The connection-Laplacian product rule and the Casimir transition constant are proved from the displayed action, the two Casimir eigenvalue identities, and the nonzero projected multiplication. These are the geometric and representation hypotheses of the lemma.

**Direct dependencies.** [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 10](../../../../paper/FPP_Classical_Revised.pdf#page=10) · [TeX source, line 465](../../../../paper/FPP_Classical_Revised.tex#L465).
