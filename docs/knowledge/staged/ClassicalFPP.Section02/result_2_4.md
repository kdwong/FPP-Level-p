---
id: classical_fpp.result_2_4
title: External theorem 2.4 — The Hermitian criterion
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.external_hermitian_statement
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 4, External theorem 2.4
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The proposition agrees with Davis–Mason-Brown, Lemma 2.4, in the semisimple setting of the Lean
    Cartan pair. The square of a Cartan-twist isomorphism is a nonzero scalar by Schur's lemma. Rescaling the
    isomorphism gives the involution in the cited statement.
---

# The Hermitian criterion

**Statement.** For an irreducible Harish-Chandra module $X$ with real infinitesimal character, $X$ is Hermitian if and only if $X\simeq X^\theta$. In particular the criterion applies when the Cartan involution is conjugation by an element of $K$.

**Proof plan.**

1. Apply [Davis–Mason-Brown, Lemma 2.4](https://arxiv.org/abs/2411.01372) to the specified irreducible module. In the outer case identify the selected representation with its twist throughout the deformation.

**Verification required.** The proposition agrees with [Davis–Mason-Brown, Lemma 2.4](https://arxiv.org/abs/2411.01372) in the semisimple setting of the Lean Cartan pair. The square of a Cartan-twist isomorphism is a nonzero scalar by Schur's lemma. Rescaling the isomorphism gives the involution in the cited statement.

**Existing declarations.** `ClassicalFPP.HarishChandraAction.HermitianCriterionStatement`.

**Direct dependencies.** [[node:classical_fpp.external_hermitian_statement|The proposition for the external Hermitian criterion]].

[Paper, p. 4](../../../../paper/FPP_Classical_Revised.pdf#page=4) · [TeX source, line 189](../../../../paper/FPP_Classical_Revised.tex#L189).
