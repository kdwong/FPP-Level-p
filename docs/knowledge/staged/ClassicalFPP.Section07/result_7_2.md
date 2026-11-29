---
id: classical_fpp.result_7_2
title: Proposition 7.2 — Quaternionic residual normal form and lowest multiplicity
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_7_1
- classical_fpp.result_2_6
- classical_fpp.standard
- classical_fpp.branching
- classical_fpp.compact
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 19–21, Proposition 7.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: When $k_i=2m+1$, another compact type can attain the same norm. Only the multiplicity of the specified
    $U$ must equal one. Omit the residual factor if $a=s=0$.
---

# Quaternionic residual normal form and lowest multiplicity

**Statement.** Let $a\ge b$ be the lengths of the two terminal compact zero strings, after interchanging the rows. Retain both strings and all further second-row sites $X_1<\cdots<X_R\le2a+1$. They form complete blocks of a residual $\mathrm{Sp}(a,s)$ with $s=b+R$ and $m=a-s\ge0$. Its lowest type is $U=(0^a\mid\lambda)$ with $\lambda=(k_R,\ldots,k_1,0^b)$ and $1\le k_i\le2m+1$. Its real inducing data are $\boxtimes_{j=1}^s\sigma_{\lambda_j}\operatorname{Nrd}^{x_j}\boxtimes1_{\mathrm{Sp}(m)}$, $x_j\ge0$, where $\sigma_l$ restricts to $\operatorname{Sym}^l\mathbb C^2$ on $\mathrm{Sp}(1)$ and is trivial on the positive center. The residual shift vanishes, and $U$ occurs once in the full induction.

**Proof plan.**

1. Write $X_i=2b+2r_i+\epsilon_i$, $k_i=2(r_i-i)+\epsilon_i$, with $i\le r_i\le i+m$ and $\epsilon_i\in\{0,1\}$. Count the paired contents $(k_i+1)/2$, the double zero-tail contents $1/2$, and the unmatched string $1,\ldots,m$. Check strict separation when the next exterior site equals $2a+2$. Opposite exterior roots cancel on a residual coordinate.
2. Use the quaternionic parameter correspondence: each paired content $\gamma$ has spectral entries $x\pm\gamma$, and the unmatched compact string gives the trivial $\mathrm{Sp}(m)$ datum. Compact reciprocity restricts $U$ to $\mathrm{Sp}(m)\times\mathrm{Sp}(1)_{\mathrm{diag}}^s$. The extremal fiber of weight $\lambda$ occurs exactly once.
3. For an arbitrary occurring type $(\xi\mid\eta)$ the prefix sums of $t_i=\xi_i+\eta_i$ dominate those of $\lambda$. Minimize $u^2+(t-u)^2+4mu$ over integers $0\le u\le t$. The minimum is discretely convex in $t$ and equals $t^2$ for $0\le t\le2m+1$. Applying the prefix inequalities and Abel summation proves minimality of the shifted compact norm.

**Verification required.** When $k_i=2m+1$, another compact type can attain the same norm. Only the multiplicity of the specified $U$ must equal one. Omit the residual factor if $a=s=0$.

**Direct dependencies.** [[node:classical_fpp.result_7_1|Lemma 7.1]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.compact|Exact compact multiplicities]].

Proposed declaration · `ClassicalFPP.quaternionicSymplectic_residual_lowestType`. The Lean proof is outstanding.

Manuscript pp. 19–21. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/07.md#result-7-2).
