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
  declarations:
  - ClassicalFPP.SectionFive.original_proposition52
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# 5.2 — The residual quaternionic symplectic representation

**Statement.** Interchange the rows so their terminal zero counts satisfy $a\geq b$. Retain both zero tails and the additional second-row sites $X_1<\cdots<X_R\leq2a+1$. Put $s=b+R$ and $m=a-s$. These entries form complete blocks. The residual group is $\mathrm{Sp}(a,s)$ with zero bottom-layer shift and lowest type
$$
U=(0^a\mid\lambda),\qquad \lambda=(k_R,\ldots,k_1,0^b),\qquad 1\leq k_i\leq2m+1.
$$
Write $\sigma_k=\operatorname{Sym}^k\mathbb C^2$ on $\mathrm{Sp}(1)$, extended trivially on positive scalars, and $\operatorname{Nrd}(q)=|q|^2$. The residual representation is the constituent containing $U$ of the normalized minimal induction
$$
\tag{12}
S(x)=\operatorname{Ind}_P^{\mathrm{Sp}(a,s)}
\left(\boxtimes_{j=1}^{s}\sigma_{\lambda_j}\operatorname{Nrd}^{x_j}\boxtimes\mathbf1_{\mathrm{Sp}(m)}\right).
$$
Here $x_j$ are the real exponents of the residual datum. The type $U$ is lowest and occurs once.

**Proof.** Write $X_i=2b+2r_i+\epsilon_i$, $\epsilon_i\in\{0,1\}$. Then $i\leq r_i\leq i+m$ and $k_i=2(r_i-i)+\epsilon_i$. The table on p. 33 gives the complete blocks and the cancellation of the shift. Restriction to the compact inducing group determines the lowest occurrence. Uniqueness of tempered cuspidal support recovers the compact factors, with [Lemma 3.10](../../../paper/03.md#L122) selecting the summand at a wall. See pp. 32–34. $\square$

## Lean verification

The complete blocks, residual ranks, vanishing shift and lowest multiplicity one for every parameter are proved. Identifying the initially given residual representation with the selected constituent of (12) is a separate assertion.

[`original_proposition52`](../../../../../lean/ClassicalFPP/SectionFiveQuaternionicProposition52.lean#L66)
