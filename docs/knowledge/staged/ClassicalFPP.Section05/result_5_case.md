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
  verdict: The conclusion holds for either order of the compact rows. The proof uses the cited results on fine
    parameters, unitary representations, direct products, cohomological induction and normalized intertwining
    operators. It derives the signed coordinates, the boundary estimates, the common normalization of the forms
    and the two compact types on the retained factor.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveOriginalConclusion
  declarations:
  - ClassicalFPP.SectionFive.original_sectionFiveConclusion
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# $G=\mathrm{Sp}(p,q)$

**Statement.** For $G=\mathrm{Sp}(p,q)$, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof.**

1. Choose an absolute spectral gap $(\ell,h)$ with $0\leq\ell<h-1$, $h$ an absolute spectral coordinate, and no absolute spectral coordinate strictly between $\ell$ and $h$. Suppose that the invariant Hermitian form is not indefinite on the first level. Normalize it to be positive there. Choose a lowest compact type. On the fine Cartan a pair of content $c$ contributes $c\pm x$ with $x\geq0$. The determinant twist on the Siegel Levi translates the centres by $(p+q+1)/2$. [[node:classical_fpp.result_2_3|Theorem 2.3]] fixes one real normalization on the entire lowest isotypic space. By [[node:classical_fpp.result_5_1|Lemma 5.1]] no negative direction on the unitary Levi can lower a coordinate of content greater than one.
2. Suppose no pair of content at most one reaches $h$. Apply the unitary boundary argument to the consecutive blocks and their contragredients. All coordinates of content below $h$ then have absolute value at most $\ell$, and all coordinates of content at least $h$ are at least $h$. Induction in stages preserves these coordinates after restoration of the half-sum of the nilradical roots. The upper segment is nonempty, and a double root makes the parabolic proper. [[node:classical_fpp.result_3_4|Lemma 3.4]] gives a contradiction.
3. Order the rows by their numbers of terminal zeros. For the retained group $\mathrm{Sp}(s+m,s)$ of [[node:classical_fpp.result_5_2|Proposition 5.2]], write $\lambda=(\lambda_1,\ldots,\lambda_s)$ for the second row and $x_i\geq0$ for the line exponents. Adjoining $0$ to the unmatched coordinates $1,\ldots,m$ gives $m\leq\ell$. Put $I=\{i:x_i+(\lambda_i+1)/2\geq h\}$. Every pair of content at most one is retained, so $I$ is nonempty.
4. If $\ell<1$, then $m=0$ and $\lambda_i\leq 2m+1=1$. Otherwise the boundary estimates of [[node:classical_fpp.result_3_2|Theorem 3.2]] exclude a reaching line of higher weight, since each retained centre is at most $m+1<h$. Hence $x_i+(\lambda_i+1)/2\leq\ell$ for $i\notin I$. For $i\in I$ with $\lambda_i=0$, the coordinate $x_i-1/2\geq h-1>\ell$ must be at least $h$, so $x_i>\ell+3/2$. If $\lambda_i=1$, then $x_i\geq h-1>\ell$, and $x_i\leq1/2$ would give $\ell<1-x_i<h$.
5. Restriction to the retained axes gives the compact weight $(0^{s+m}\mid\lambda)$. The noncompact shift vanishes on those axes. For a proper Levi, the tensor product rule identifies the corresponding isotypic space with the exterior compact type held fixed. For the whole group, only the ordering of the rows changes. The same restriction computes both possible signed changes of weight.
6. The ordinary correspondence and reordering of associated parabolics place the retained constituent in the prescribed induction. By [[node:classical_fpp.result_5_2|Proposition 5.2]] the lowest type has multiplicity one, so it selects that constituent at the initial point. [[node:classical_fpp.result_5_3|Proposition 5.3]] gives opposite signs on the lowest type and a neighbour. The neighbour raises the first zero of the first row and either lowers the last one or raises the first zero of the second row. By [[node:classical_fpp.result_2_3|Theorem 2.3]] for a proper Levi, or by transport of the form for the whole group, both signs occur on the first level of $X$, a contradiction. $\square$

**Scope.** The conclusion holds for either order of the compact rows. The proof uses the cited results on fine parameters, unitary representations, direct products, cohomological induction and normalized intertwining operators. It derives the signed coordinates, the boundary estimates, the common normalization of the forms and the two compact types on the retained factor.

**Existing declarations.** `ClassicalFPP.SectionFive.exists_lowest_rows`, `ClassicalFPP.SectionFive.selected_absolute_gap`, `ClassicalFPP.SectionFive.fine_coordinates`, `ClassicalFPP.SectionFive.parameter_stages`, `ClassicalFPP.SectionFive.selected_segments`, `ClassicalFPP.SectionFive.no_separated_segment`, `ClassicalFPP.SectionFive.siegel_normalization`, `ClassicalFPP.SectionFive.CartanData.Describes.boundary`, `ClassicalFPP.SectionFive.siegel_boundary`, `ClassicalFPP.SectionFive.CartanData.Spectrum.small_crossing`, `ClassicalFPP.SectionFive.TailOrder.exists_order`, `ClassicalFPP.SectionFive.retained_lines`, `ClassicalFPP.SectionFive.CartanData.moving_lines`, `ClassicalFPP.SectionFive.TailOrder.axes_range`, `ClassicalFPP.SectionFive.TailOrder.base`, `ClassicalFPP.SectionFive.TailOrder.change`, `ClassicalFPP.SectionFive.ZeroFactor.positions`, `ClassicalFPP.SectionFive.retained_parameters`, `ClassicalFPP.SectionFive.original_proposition52`, `ClassicalFPP.SectionFive.quaternionicResidualSelectedFamily`, `ClassicalFPP.SectionFive.retained_first_level`, `ClassicalFPP.SectionFive.quaternionic_proposition53_first_level`, `ClassicalFPP.UnitarySignatureContext.two_sided_boundary`.

**Direct dependencies.** [[node:classical_fpp.result_2_3|Theorem 2.3]], [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.result_3_3|Lemma 3.3]], [[node:classical_fpp.result_3_4|Lemma 3.4]], [[node:classical_fpp.result_5_1|Lemma 5.1]], [[node:classical_fpp.result_5_2|Proposition 5.2]], [[node:classical_fpp.result_5_3|Proposition 5.3]], [[node:classical_fpp.section_five_proofs|Residual contents and local symplectic calculations in Section 5]].

[Paper, p. 20](../../../../paper/FPP_Classical_Revised.pdf#page=20) · [TeX source, line 1094](../../../../paper/FPP_Classical_Revised.tex#L1094).
