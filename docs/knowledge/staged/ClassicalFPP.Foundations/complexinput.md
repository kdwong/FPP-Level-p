---
id: classical_fpp.complexinput
title: The complex-group reduction and its detecting compact types
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.cohom
- classical_fpp.level
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 2, 30, Theorem 1.1 and its proof
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Identify the infinitesimal character, compact group and first-level convention in the cited complex-group
    theorem.
---

# The complex-group reduction and its detecting compact types

**Statement.** Let $G$ be a complex classical group regarded as a real group, and let $X$ be an irreducible Hermitian module of real infinitesimal character with no proper weakly good cohomological realization. For its dominant real infinitesimal character $\Lambda$ and invariant form $h$, the complex case used from Dong–Wong, §§2–4, is
$$
\exists\alpha\text{ simple}:\langle\Lambda,\alpha^\vee\rangle>1
\quad\Longrightarrow\quad
\exists x_+,x_-\in X_{\le\mathfrak p}:\ h(x_+,x_+)>0>h(x_-,x_-).
$$

**Proof plan.**

1. Relate $(\lambda_L,\lambda_R)$, the selected dominant representative and the compact diagonal group to the algebraic pair of a complex group regarded as real. Match the hypotheses on each residual factor.

**Verification required.** Apply Dong–Wong, Sections 2–4, after identifying the dominant parameter, the first noncompact level and the exclusion of a proper weakly good realization for the complex group regarded as real.

**Direct dependencies.** [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.level|All lowest types and their first noncompact level]].

Proposed declaration · `ClassicalFPP.dongWong_complexInputs`. The Lean proof is outstanding.
