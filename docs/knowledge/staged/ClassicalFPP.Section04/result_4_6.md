---
id: classical_fpp.result_4_6
title: Lemma 4.6 — Plateau normal form
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_4_1
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 14, Lemma 4.6
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The plateau and content assertions are proved for every dominant integral compact weight, including
    empty plateaux and empty exterior tails. The proof uses the weight and its maximal upper plateau and does
    not invoke Lemma 4.4. Lemma 4.4 is needed separately to identify the prescribed inducing representation
    when these combinatorial assertions are applied to it.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourPlateauBlocks
  declarations:
  - ClassicalFPP.SectionFour.plateau_normal_form
  - ClassicalFPP.SectionFour.exists_plateau_normal_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Plateau normal form

**Statement.** Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=U(n)$. Write $c_i$ for the signed contents of [[node:classical_fpp.result_4_1|Lemma 4.1]], $P=\#\{i:c_i>1/2\}$, $Q=\#\{i:c_i<-1/2\}$, $n_0=n-P-Q$, and $\kappa_0=P-Q$. In the central datum of [[node:classical_fpp.result_4_4|Lemma 4.4]] the lowest weight is $\mu^0=(1^{s+j},0^b,(-1)^s)$, with $s$ discrete series planes of lowest circle degree two, $j$ sign lines and $b$ trivial lines. Assume all moving lines of this datum have trivial character. Retain the maximal upper plateau of $p$ entries $\kappa_0+1$ ending at $P$ (take $p=0$ if absent). Retain also its $q$ negative exterior absolute sites $X_i=n_0+2r_i+\epsilon_i\leq n_0+2p+1$, in increasing order, with $\epsilon_i\in\{0,1\}$. Put $m=p-q$, $A=m+1$, $R=s+q$. The retained positions are unions of entire blocks. Each new pair has content $\gamma_i=r_i-i+(1+\epsilon_i)/2$, and the unmatched contents are $1,\ldots,m$.

**Proof.**

1. Count smaller sites on the plateau and at each paired negative site.
2. Check the first exterior site on each side and prove that its content exceeds every retained content. $\square$

**Scope.** The plateau and content assertions are proved for every dominant integral compact weight, including empty plateaux and empty exterior tails. The proof uses the weight and its maximal upper plateau and does not invoke [[node:classical_fpp.result_4_4|Lemma 4.4]]. [[node:classical_fpp.result_4_4|Lemma 4.4]] is needed separately to identify the prescribed inducing representation when these combinatorial assertions are applied to it.

**Existing declarations.** `ClassicalFPP.SectionFour.absoluteSites_plateau_decomposition`, `ClassicalFPP.SectionFour.plateauExteriorSites_near_boundary`, `ClassicalFPP.SectionFour.plateau_complete_content_blocks`, `ClassicalFPP.splitSymplectic_plateau_pair_contents`, `ClassicalFPP.splitSymplectic_plateau_unmatched_content`, `ClassicalFPP.splitSymplectic_plateau_unmatched_enumeration`, `ClassicalFPP.splitSymplectic_plateau_first_exterior_gap`.

**Direct dependencies.** [[node:classical_fpp.result_4_1|Lemma 4.1]].

[Paper, p. 14](../../../../paper/FPP_Classical_Revised.pdf#page=14) · [TeX source, line 724](../../../../paper/FPP_Classical_Revised.tex#L724).
