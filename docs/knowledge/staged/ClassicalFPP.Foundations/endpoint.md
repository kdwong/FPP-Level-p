---
id: classical_fpp.endpoint
title: Rank-one unitarity at the endpoint
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.standard
- classical_fpp.image
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 39–40
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The endpoint assertion is independent of the all-classical Theorem 1.1.
---

# Rank-one unitarity at the endpoint

**Statement.** For $\mathrm{SO}_0(2n,1)$ and an integral inducing weight $b$ with $j$ positive entries, the selected quotient is unitary for $0<\nu\le n-j-\tfrac12$ in the restricted-root normalization of Appendix A. In rank one with $n=1$ the integral endpoint is $\tfrac12$.

**Proof plan.**

1. Match the normalized parameter and the selected compact type to the rank-one unitary classification of Arends–Bang-Jensen–Frahm. Identify the endpoint irreducible subquotient specified in Theorem A.2.

**Verification required.** The endpoint assertion is independent of the all-classical [[node:classical_fpp.result_1_1|Theorem 1.1]].

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.image|The image of the normalized long intertwiner]].

Proposed declaration · `ClassicalFPP.orthogonalRankOne_endpoint`. The Lean proof is outstanding.
