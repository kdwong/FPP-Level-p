---
id: classical_fpp.result_5_2
title: Proposition 5.2 — The residual quaternionic symplectic representation
kind: proposition
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_10
- classical_fpp.result_5_1
- classical_fpp.section_five_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 32, Proposition 5.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveQuaternionicProposition52
  - AlgebraicFPP.Symplectic.QuaternionicProposition52Member
  - AlgebraicFPP.Symplectic.QuaternionicProposition52Real
  declarations:
  - ClassicalFPP.SectionFive.original_proposition52
  - ClassicalFPP.SectionFive.proposition52_retained_constituent
  - ClassicalFPP.SectionFive.proposition52_real_parameter
---

# 5.2 — The residual quaternionic symplectic representation

**Statement.** Interchange the rows so their terminal zero counts satisfy $`a\geq b`$. Retain both zero tails and the additional second-row sites $`X_1<\cdots<X_R\leq2a+1`$. Put $`s=b+R`$ and $`m=a-s`$. These entries form complete blocks. The residual group is $`\mathrm{Sp}(a,s)`$ with zero bottom-layer shift and lowest type
```math
U=(0^a\mid\lambda),\qquad \lambda=(k_R,\ldots,k_1,0^b),\qquad 1\leq k_i\leq2m+1.
```
Write $`\sigma_k=\mathrm{Sym}^k\mathbb C^2`$ on $`\mathrm{Sp}(1)`$, extended trivially on positive scalars, and $`\mathrm{Nrd}(q)=|q|^2`$. The residual representation is the constituent containing $`U`$ of the normalized minimal induction
```math
\tag{12}
S(x)=\mathrm{Ind}_P^{\mathrm{Sp}(a,s)}
\left(\boxtimes_{j=1}^{s}\sigma_{\lambda_j}\,\mathrm{Nrd}^{x_j}\boxtimes\mathbf1_{\mathrm{Sp}(m)}\right).
```
Here $`x_j`$ are the real exponents of the residual datum. The type $`U`$ is lowest and occurs once.

**Proof.** Write $`X_i=2b+2r_i+\epsilon_i`$, $`\epsilon_i\in\{0,1\}`$. Then $`i\leq r_i\leq i+m`$ and $`k_i=2(r_i-i)+\epsilon_i`$. The table on p. 33 gives the complete blocks and the cancellation of the shift. Restriction to the compact inducing group determines the lowest occurrence. Uniqueness of tempered cuspidal support recovers the compact factors, with [Lemma 3.10](../../../paper/03.md#L122) selecting the summand at a wall. See pp. 32–34. $`\square`$

## Lean verification

The retained blocks have zero shift. The real-parameter theorem identifies the initial constituent. In each chamber the simple subquotient containing the indicated lowest type is unique up to isomorphism.

**Assumptions.** [7(b)](../../../paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(b)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators)

**Lean.** [`original_proposition52`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicProposition52.lean#L66) · [`proposition52_retained_constituent`](../../../../../lean/AlgebraicFPP/Symplectic/QuaternionicProposition52Member.lean#L90) · [`proposition52_real_parameter`](../../../../../lean/AlgebraicFPP/Symplectic/QuaternionicProposition52Real.lean#L51)
