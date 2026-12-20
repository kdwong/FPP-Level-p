---
id: classical_fpp.good_range_reflects_unitarity
title: Reflection of unitarizability in the good range
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.cohom
- classical_fpp.normalized_hermitian_factorization
- classical_fpp.forms
- classical_fpp.rational_hermitian_dual
- classical_fpp.hermitian_signature_positivity
- classical_fpp.weakly_good_def
source:
  spans:
  - artifact: vogan-unitarizability-1984
    locator: Theorems 1.3(b) and 6.3
---

# Reflection of unitarizability in the good range

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a $\theta$-stable parabolic subalgebra, let $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$, and let $Z$ be an irreducible $(\mathfrak l,L\cap K)$ Harish–Chandra module with infinitesimal character $\lambda$. Suppose $\operatorname{Re}\langle\lambda+\rho(\mathfrak u),\beta^\vee\rangle>0$ for every root $\beta$ of $\mathfrak u$. If the right cohomologically induced module $\mathcal R^S_{\mathfrak q}(Z)$ is unitarizable, then $Z$ is unitarizable. [Vogan, Theorem 1.3(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-unitarizability-annals-1984.pdf)

**Contrapositive.** Under the same hypotheses, if $Z$ is nonunitarizable, then $\mathcal R^S_{\mathfrak q}(Z)$ is nonunitarizable.

**Proof plan.**

1. Use Hermitian duality and the good-range correspondence on irreducible modules to recover a nonzero invariant Hermitian form on $Z$ from Hermitian self-duality of $\mathcal R^S_{\mathfrak q}(Z)$. In the good range the latter module is nonzero and irreducible. Lean verifies that a nonzero map from an irreducible algebraic pair module to its rational Hermitian dual gives a nondegenerate invariant form, by Hermitian transposition.
2. Apply Vogan's signature comparison. The two formal compact characters counting the positive and negative dimensions of the Levi form admit finite integer expansions in the compact characters of tempered irreducible modules with real infinitesimal character. Cohomological induction carries these expansions, with their coefficients, to the corresponding expansions for the induced form. The comparison on bottom-layer multiplicity spaces enters the proof of this character identity. Establish the linear independence of the compact characters of the distinct induced tempered modules in the strict good range. [Vogan, Theorems 1.5 and 6.3 and Corollaries 3.45 and 6.15](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-unitarizability-annals-1984.pdf)
3. By irreducibility, a nonzero invariant Hermitian form differs from a positive definite one by a nonzero real scalar whenever the module is unitarizable. Choose the sign so that the induced form is positive. Its negative character is zero. Linear independence forces every coefficient of the negative expansion to vanish. Hence the negative character on $Z$ is zero and the Levi form is positive definite.

**Verification required.** Establish the good-range correspondence, the signature character comparison, and the independence assertion for the algebraic pair modules. Lean verifies the implication from vanishing of the transferred negative character and verifies preservation of nonunitarizability conditional on reflection of unitarizability. The multiplicity-one lowest-type criterion for linear independence is also verified.

Proposed declaration · `ClassicalFPP.goodRange_unitary_reflects`. The Lean proof is outstanding.
