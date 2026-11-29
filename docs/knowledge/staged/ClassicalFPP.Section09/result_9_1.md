---
id: classical_fpp.result_9_1
title: Lemma 9.1 — Minimal genuine spin principal series
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_2_2
- classical_fpp.result_2_4
- classical_fpp.result_2_8
- classical_fpp.spin
- classical_fpp.standard
- classical_fpp.rankone
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 28–29, Lemma 9.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Construct the above $K_1$- and $M_1$-maps and identify the chosen positive-root and Weyl conventions with
    the global normalized end factor. Prove that spectator multiplicities are unchanged by its action. The direct
    differential calculation supplies the missing step in place of an inference from equal Casimir eigenvalues.
---

# Minimal genuine spin principal series

**Statement.** Let $G=\operatorname{Spin}_0(c+d,c)$ with $d=2a+1\ge1$, $c\ge1$, or $d=0$, $c\ge2$. Let $E,F$ be the compact defining spaces, $S_E,S_F$ a spin module in odd dimension or a chosen half-spin in even dimension, and $S'_E$ the target of Clifford multiplication by $E_{\mathbb C}$. If a genuine minimal principal series of real parameter contains $U=S_E\boxtimes S_F$, let $J$ be the constituent containing $U$, assumed Hermitian when $d=0$. Outside the fundamental parallelepiped, the form positive on $U$ has a negative vector on a constituent of $S'_E\boxtimes(F_{\mathbb C}\otimes S_F)$.

**Proof plan.**

1. Compute the angular character on the group $D$ of even subsets of $[c]$. In even split rank it is $(|D|/2)(1_{\varnothing}+\varepsilon1_{[c]})$ with the full-subset scalar $\varepsilon$; otherwise it is $|D|1_{\varnothing}$. Character orthogonality gives multiplicity one for the permitted inducing character. Move the high lines, or all lines at a terminal violation. Clifford projection is nonzero by independence of their axes. Exchange degrees are integral and at most two.
2. Derive the rank-one end transition separately from 9.4. In $\mathfrak{so}(d+1,1)$ fix spatial basis $e_0,\ldots,e_d$, time axis $t$, boosts $Y_j=e_jt^T+te_j^T$ and $H=Y_0$. Put $L_{0j}=e_0e_j^T-e_je_0^T$. Since $[H,Y_j]=L_{0j}$ and $[H,L_{0j}]=Y_j$, $(Y_j+L_{0j})/2$ is a positive-root vector and the compact term of 2.2 is $W_{Y_j}=L_{0j}$ for $j>0$. For the Clifford convention $c(e)^2=-1$ on unit vectors, $dS(L_{0j})=-c(e_0)c(e_j)/2$. Here $[H,Z_j]=Z_j$ for the $d$ root vectors $Z_j$, so $\rho_P(H)=d/2$ when $\nu(H)=x$. Both the split and the derived-Levi term vanish for $j>0$, and $W_H=0$.
3. Let $\Delta^\pm$ be the two half-spins of $K_1=\operatorname{Spin}(d+1)$. Each restricts irreducibly to the residual spin $\sigma$ of $M_1=\operatorname{Spin}(d)$. Choose the evaluation isomorphism $\phi_+:\Delta^+\to\sigma$ of $M_1$-modules and put $\phi_-=\phi_+c(e_0)$ on $\Delta^-$, since $M_1$ fixes $e_0$. The canonical $K_1$-map $\iota(v)=\sum_{j=0}^d e_j\otimes c(e_j)v$ embeds $\Delta^-$ in the vector tensor $\Delta^+$. On this map the $j=0$ term of 2.2 gives $(x+d/2)\phi_-(v)$. Each $j>0$ contributes $-\phi_+(dS(L_{0j})c(e_j)v)=-\phi_-(v)/2$. Their sum is $x\phi_-(v)$. Since the section map is $T_\Psi(w)(k)=\Psi(k^{-1}w)$, equality on every $v$ at the identity identifies the entire $K_1$-intertwiner with $xT_{\phi_-}$, not merely one matrix entry.
4. Use a fixed Weyl identification of the inducing fiber to compare $x$ with $-x$. On the two multiplicity-one local types the intertwining relation becomes $a_-(x)x=-x a_+(x)$ in the fixed compact picture. Normalizing on $\Delta^+$ gives $a_-=-1$ for $x\ne0$, up to a fixed change of fiber identification. Interchanging the half-spins gives the reverse statement. For $d=1$ the compact circle has weights $\pm1/2$ and restricts on both to the same genuine character of $\operatorname{Spin}(1)$; the calculation has one tangent term $-\phi_-/2$. When $d>0$ restriction of the large spinor factor to the end $K_1$ has only half-spin constituents, and the other compact factor is a spectator. Thus all contributing local copies have a regular nonzero scalar at each moving $x>0$. For $d=0$ there is no end factor. With sorting, Hermiticity and the fixed tempered summand checked, apply 2.8.

**Verification required.** Construct the above $K_1$- and $M_1$-maps and identify the chosen positive-root and Weyl conventions with the global normalized end factor. Prove that spectator multiplicities are unchanged by its action. The direct differential calculation supplies the missing step in place of an inference from equal Casimir eigenvalues.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.result_2_4|Remark 2.4]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.spin|Compact spinors and Clifford multiplication]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.rankone|Rank-one normalized transitions]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.spinMinimalPrincipalFirstLevel`. The Lean proof is outstanding.

Manuscript pp. 28–29. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-1).
