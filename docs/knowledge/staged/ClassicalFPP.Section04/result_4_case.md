---
id: classical_fpp.result_4_case
title: Conclusion 4.case — $G=\mathrm{Sp}(2n,\mathbb R)$
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_4_3
- classical_fpp.result_4_5
- classical_fpp.result_4_10
- classical_fpp.classical_coroot_coordinates
- classical_fpp.symplectic_spectral_gap
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 16, conclusion of Section 4
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The proof identifies the line characters of the selected ordinary quotient, constructs the enlarged
    induction and transfers the two signs in both orientations. The cited general results on classification,
    induction and intertwining operators and the signature refinements of Theorems 3.1 and 3.2 remain hypotheses.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourConclusion
  declarations:
  - ClassicalFPP.SectionFour.original_sectionFourConclusion
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# $G=\mathrm{Sp}(2n,\mathbb R)$

**Statement.** For $G=\mathrm{Sp}(2n,\mathbb R)$, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. Fix an integral lowest $K$-type $\delta$ and the positive system attached to its highest weight. Assume that the invariant Hermitian form is nondegenerate. Assume the unitary signature statements of Theorems 3.1 and 3.2 and use the cited results on cohomological induction, unitary groups, the fine and ordinary Langlands classifications, discrete series and normalized intertwining operators. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof.**

1. Suppose that the form is semidefinite on $X_{\leq\mathfrak p}$. Normalize it to be positive there. Choose a gap $(\ell,h)$ in the absolute spectral coordinates with $0\leq\ell<h-1$. By [[node:classical_fpp.result_4_3|Proposition 4.3]] and the comparison at the central cut, the ordinary quotient of [[node:classical_fpp.result_4_5|Proposition 4.5]] has a nonempty set $E$ of lines of exponent at least $h$. A sign line in $E$ contradicts positivity by [[node:classical_fpp.result_4_5|Proposition 4.5]].
2. Otherwise orient the lowest weight by reflection if necessary. Restrict the fine parameter to the Levi of the selected plateau. Form a second dominant ordinary presentation of the same central factor. Uniqueness of ordinary cuspidal support identifies the line characters before the shift. Each pair of contents $\pm\gamma$ gives a plane of degree $2\gamma+1$. The unpaired contents $1,\ldots,m$ give the scalar holomorphic factor of lowest weight $\det^{m+1}$, trivial for $m=0$. The shift multiplies every line character by $\operatorname{sgn}^{m}$.
3. [[node:classical_fpp.result_4_3|Proposition 4.3]] bounds the absolute values of the two coordinates $t\pm\gamma$ of each plane and the unpaired contents by $\ell$. The gap bounds every fixed line by $\ell$. Choose a dominant order in which $E$ remains separated along the ray. Group the equal exponents and select an irreducible tempered summand on which the initial quotient map is nonzero. The corresponding long images retain the lowest type and give the prescribed quotient at the initial point.
4. [[node:classical_fpp.result_4_10|Proposition 4.10]] gives opposite signs on the retained factor. For a proper Levi, tensor with the unchanged exterior type and restore the horizontal two-strip. The bottom-layer comparison transfers both signs with one common scalar. Undoing any reflection gives the same contradiction on $X_{\leq\mathfrak p}$. $\square$

**Scope.** The proof identifies the line characters of the selected ordinary quotient, constructs the enlarged induction and transfers the two signs in both orientations. The cited general results on classification, induction and intertwining operators and the signature refinements of Theorems 3.1 and 3.2 remain hypotheses.

**Existing declarations.** `ClassicalFPP.SectionFour.selectedMovingLines_of_proposition45`, `ClassicalFPP.SectionFour.central_ordinary_presentation`, `ClassicalFPP.SectionFour.selectedLines_parameters`, `ClassicalFPP.SectionFour.fineParameters_chain_bound`, `ClassicalFPP.SectionFour.holomorphic_series`, `ClassicalFPP.SectionFour.enlarged_langlands_family`, `ClassicalFPP.SectionFour.original_proposition410`, `ClassicalFPP.SectionFour.plateau_deformation`, `ClassicalFPP.SectionFour.enlarged_induction`.

**Direct dependencies.** [[node:classical_fpp.result_4_3|Proposition 4.3]], [[node:classical_fpp.result_4_5|Proposition 4.5]], [[node:classical_fpp.result_4_10|Proposition 4.10]], [[node:classical_fpp.classical_coroot_coordinates|Simple-coroot coordinates in types A, B, C and D]], [[node:classical_fpp.symplectic_spectral_gap|Spectral gaps and symplectic endpoint inequalities]].

[Paper, p. 16](../../../../paper/FPP_Classical_Revised.pdf#page=16) · [TeX source, line 875](../../../../paper/FPP_Classical_Revised.tex#L875).
