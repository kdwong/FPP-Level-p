---
id: classical_fpp.result_5_case
title: Conclusion 5.case — $G=\mathrm{Sp}(p,q)$
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section05
topics:
- ClassicalFPP.Section05
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_5_1
- classical_fpp.result_5_2
- classical_fpp.result_5_3
- classical_fpp.section_five_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 20, conclusion of Section 5
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The implication is proved for either order of the compact rows, conditional on the selected deformation
    in Proposition 5.3. The proof uses Theorem 2.3, the unitary signature theorems, good-range irreducibility,
    and the identifications of the inducing parameters, compact types and Hermitian forms for the unitary chains
    and the retained factor.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveConclusion
  declarations:
  - ClassicalFPP.SectionFive.sectionFiveConclusion
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# $G=\mathrm{Sp}(p,q)$

**Statement.** For $G=\mathrm{Sp}(p,q)$, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof.**

1. Choose an absolute spectral gap $(\ell,h)$ with $0\leq\ell<h-1$, $h$ an absolute spectral coordinate, and no absolute spectral coordinate strictly between $\ell$ and $h$. Assume the identifications specified below. Suppose, for the sake of contradiction, that the invariant form is not indefinite on the first level. By [[node:classical_fpp.result_5_1|Lemma 5.1]] a directional witness cannot lower a coordinate of content greater than one.
2. If no pair of content $1/2$ or $1$ reaches $h$, the argument of [[node:classical_fpp.result_3_3|Lemma 3.3]] using [[node:classical_fpp.result_3_1|Theorem 3.1]] and [[node:classical_fpp.result_3_2|Theorem 3.2]] separates the chains at the content cut $h$. The upper segment is nonempty and a double root gives a proper parabolic. [[node:classical_fpp.result_3_4|Lemma 3.4]] contradicts the hypothesis on induction.
3. Order the rows by their numbers of terminal zeros. For the retained group $\mathrm{Sp}(s+m,s)$ of [[node:classical_fpp.result_5_2|Proposition 5.2]], write $\lambda=(\lambda_1,\ldots,\lambda_s)$ for the second row and $x_i\geq0$ for the line exponents. The unmatched string $0,1,\ldots,m$ gives $m\leq\ell$. Put $I=\{i:\lambda_i\leq1,\ x_i+(\lambda_i+1)/2\geq h\}$. Then $I$ is nonempty.
4. If $\ell<1$, then $m=0$ and all retained weights are at most one. Otherwise the boundary estimates of [[node:classical_fpp.result_3_2|Theorem 3.2]] exclude a reaching line of higher weight, since each retained centre is at most $m+1<h$. Hence $x_i+(\lambda_i+1)/2\leq\ell$ for $i\notin I$. For $i\in I$ with $\lambda_i=0$, the coordinate $x_i-1/2\geq h-1>\ell$ must be at least $h$, so $x_i>\ell+3/2$. If $\lambda_i=1$, then $x_i\geq h-1>\ell$, and $x_i\leq1/2$ would give $\ell<1-x_i<h$.
5. [[node:classical_fpp.result_5_2|Proposition 5.2]] fixes the lowest type $(0^{s+m}\mid\lambda)$ with multiplicity one on the whole ray. By [[node:classical_fpp.result_5_3|Proposition 5.3]] the selected constituent has opposite signs on this type and a neighbour. The neighbour raises the first zero of the first row and either lowers the last one or raises the first zero of the second row. The isotypic identifications and [[node:classical_fpp.result_2_3|Theorem 2.3]] transfer the two signs to the first level of $X$, a contradiction. $\square$

**Scope.** The implication is proved for either order of the compact rows, conditional on the selected deformation in [[node:classical_fpp.result_5_3|Proposition 5.3]]. The proof uses [[node:classical_fpp.result_2_3|Theorem 2.3]], the unitary signature theorems, good-range irreducibility, and the identifications of the inducing parameters, compact types and Hermitian forms for the unitary chains and the retained factor.

**Existing declarations.** `ClassicalFPP.SectionFive.fixed_string_bound`, `ClassicalFPP.SectionFive.exists_moving_line`, `ClassicalFPP.SectionFive.fixed_line_bound`, `ClassicalFPP.SectionFive.moving_line_bound`, `ClassicalFPP.SectionFive.exists_lowest_rows`, `ClassicalFPP.SectionFive.TailOrder.exists_order`, `ClassicalFPP.SectionFive.selected_absolute_gap`, `ClassicalFPP.SectionFive.selected_segments`, `ClassicalFPP.SectionFive.no_separated_segment`, `ClassicalFPP.SectionFive.paired_block_strict_direction`, `ClassicalFPP.SectionFive.UnitaryChain.separation`, `ClassicalFPP.SectionFive.retained_content`, `ClassicalFPP.SectionFive.QuaternionicSpectrum.fixed_coordinates`, `ClassicalFPP.SectionFive.QuaternionicSpectrum.deformation`, `ClassicalFPP.SectionFive.excludes_large_of_comparison`, `ClassicalFPP.SectionFive.selected_residual_signs`, `ClassicalFPP.SectionFive.ResidualPosition.indefinite`, `ClassicalFPP.SectionFive.retained_first_level`.

**Direct dependencies.** [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.result_3_3|Lemma 3.3]], [[node:classical_fpp.result_3_4|Lemma 3.4]], [[node:classical_fpp.result_5_1|Lemma 5.1]], [[node:classical_fpp.result_5_2|Proposition 5.2]], [[node:classical_fpp.result_5_3|Proposition 5.3]], [[node:classical_fpp.section_five_proofs|Residual contents and local symplectic calculations in Section 5]].

[Paper, p. 20](../../../../paper/FPP_Classical_Revised.pdf#page=20) · [TeX source, line 1094](../../../../paper/FPP_Classical_Revised.tex#L1094).
