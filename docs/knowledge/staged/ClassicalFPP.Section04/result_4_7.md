---
id: classical_fpp.result_4_7
title: Lemma 4.7 — Restriction of the enlarged lowest type and its neighbors
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_4_4
- classical_fpp.result_4_6
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 15, Lemma 4.7
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Both assertions were checked in Lean, including rank zero. The derivation of the enlarged datum
    uses `Lemma44Statement` as an explicit hypothesis. The residual factor is specified by an irreducible Harish-Chandra
    module with a nonzero scalar lowest vector of weight $\det^A$. The declarations use only `propext`, `Classical.choice`,
    and `Quot.sound`.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourLemma47Formalization
  - ClassicalFPP.SectionFourLemma47RankZero
  - ClassicalFPP.SectionFourLemma47
  declarations:
  - ClassicalFPP.SectionFour.lemma47_enlarged_data
  - ClassicalFPP.SectionFour.lemma47SplitStandardModule_zero_finrank
  - ClassicalFPP.SectionFour.lemma47_zero_no_upper_neighbours
  - ClassicalFPP.SectionFour.lemma47_positive_rank
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Restriction of the enlarged lowest type and its neighbors

**Statement.** Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=U(n)$. Write $c_i$ for the signed contents of [[node:classical_fpp.result_4_1|Lemma 4.1]], $P=\#\{i:c_i>1/2\}$, $Q=\#\{i:c_i<-1/2\}$, $n_0=n-P-Q$, and $\kappa_0=P-Q$. In the central datum of [[node:classical_fpp.result_4_4|Lemma 4.4]] the lowest weight is $\mu^0=(1^{s+j},0^b,(-1)^s)$, with $s$ discrete series planes of lowest circle degree two, $j$ sign lines and $b$ trivial lines. Assume all moving lines of this datum have trivial character. Retain the maximal upper plateau of $p$ entries $\kappa_0+1$ ending at $P$ (take $p=0$ if absent). Retain also its $q$ negative exterior absolute sites $X_i=n_0+2r_i+\epsilon_i\leq n_0+2p+1$, in increasing order, with $\epsilon_i\in\{0,1\}$. Put $m=p-q$, $A=m+1$, $R=s+q$. Let $k_1\leq\cdots\leq k_R$ be the plane degrees, two on the original planes and $2\gamma_i+1$ on each pair of [[node:classical_fpp.result_4_6|Lemma 4.6]]. Set $N=m+2R+j+b$ and $\eta=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R)$. The other inducing factors are $j$ lines of parity $A$, $b$ lines of parity $A-1$, and the holomorphic discrete series $H_m$ of $\mathrm{Sp}(2m,\mathbb R)$ of lowest type $\det^A$ (with $H_0=1$). Let $S$ be the resulting standard module. Then $[S:V_\eta]=1$. For each constituent $V_\tau$ of $V_\eta\otimes\operatorname{Sym}^2\mathbb C^N$ with $\tau_1\leq A+1$, each product fiber of the compact inducing subgroup contributing to $V_\tau$ has precisely one change from the original fiber, either $(A,A-k_i)\mapsto(A+1,A-k_i+1)$ on a plane or $A-1\mapsto A+1$ on a line.

**Proof.**

1. Compact Frobenius reciprocity identifies $[S:V_\eta]$ with the dimension of the space of intertwiners from the restricted compact type to the inducing coefficient. Evaluation at the source extremal vector embeds this space in the one-dimensional space on which the plane rotations, line signs, and residual compact group act by the prescribed character. Averaging a rank-one map over the finite group of plane reflections gives an intertwiner with nonzero value on the extremal vector. The distinct conjugate characters ensure that the other reflection terms vanish there.
2. A nonzero intertwiner on a contributing compact product constituent detects a diagonal weight. Order its two coordinates on each plane. The ambient highest-weight bounds, the trace excess of two, and the inducing coefficient's character conditions imply one of the two stated changes for this ordered weight. A highest-weight vector exists in the constituent by minimizing the sum of the weight coordinates weighted by their positions within the blocks. Each strictly upper root decreases that sum. The constituent's highest weight has the same trace on each block, and the first coordinate on every plane can only increase. The ambient bounds then give the same alternative for the highest weight.
3. In rank zero the inducing coefficient is the trivial line and the upper symmetric square is zero. $\square$

**Scope.** Both assertions were checked in Lean, including rank zero. The derivation of the enlarged datum uses `Lemma44Statement` as an explicit hypothesis. The residual factor is specified by an irreducible Harish-Chandra module with a nonzero scalar lowest vector of weight $\det^A$. The declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

**Existing declarations.** `ClassicalFPP.SectionFour.lemma47_enlarged_data`, `ClassicalFPP.SectionFour.lemma47_positive_rank`, `ClassicalFPP.SectionFour.lemma47SplitStandardModule_zero_finrank`, `ClassicalFPP.SectionFour.lemma47_zero_no_upper_neighbours`.

**Direct dependencies.** [[node:classical_fpp.result_4_4|Lemma 4.4]], [[node:classical_fpp.result_4_6|Lemma 4.6]], [[node:classical_fpp.section_four_proofs|Signed contents, central weights and local constants in Section 4]].

[Paper, p. 15](../../../../paper/FPP_Classical_Revised.pdf#page=15) · [TeX source, line 762](../../../../paper/FPP_Classical_Revised.tex#L762).
