---
id: classical_fpp.bottom
title: Signature on the selected bottom layer
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.cohom
- classical_fpp.level
- classical_fpp.forms
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 3, 6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: For every proposed first-level application also prove $V_{\mu+\Delta}\subset V_\mu\otimes\mathfrak p$.
    The conclusion about signatures concerns the bottom-layer image.
---

# Signature on the selected bottom layer

**Statement.** For the lowest-type correspondence of Salamanca-Riba–Vogan, let $\mathfrak q\supseteq\mathfrak q_a$ determine the inducing module $Z$ and the selected irreducible constituent $X$. If $\xi$ is the inducing lowest weight and $\mu=\xi+2\rho(\mathfrak u\cap\mathfrak p)$, then a corresponding bottom-layer type $\xi+\Delta$ with $\mu+\Delta$ compact dominant has a signature-preserving image in $X[\mu+\Delta]$ relative to the chosen lowest-type normalization.

**Proof plan.**

1. Define $\lambda_a(\mu)$ by the orthogonal projection in §2.1 and the parabolic by its roots. Match Salamanca-Riba–Vogan, Propositions 2.8, 2.12 and [Theorem 2.13](https://math.mit.edu/~dav/unitAMrev.pdf), Knapp–Vogan, [Corollary 11.228](https://www.math.stonybrook.edu/~aknapp/books/kv.html), and Wong, Theorems 2.1 and 2.7. Relate the inducing and ambient multiplicity forms on the designated image through each intermediate Levi.

**Verification required.** For every proposed first-level application also prove $V_{\mu+\Delta}\subset V_\mu\otimes\mathfrak p$. The conclusion about signatures concerns the bottom-layer image.

**Direct dependencies.** [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.level|All lowest types and their first noncompact level]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]].

Proposed declaration · `ClassicalFPP.bottomLayer_signatureEmbedding`. The Lean proof is outstanding.
