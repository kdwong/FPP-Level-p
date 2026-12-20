---
id: classical_fpp.result_4_case
title: Conclusion 4.case — $G=\mathrm{Sp}(2n,\mathbb R)$
kind: theorem
status: proved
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
  verdict: The specialization invokes Proposition 4.5 and Proposition 4.10. The remaining hypotheses identify
    the absolute real exponents of the selected zero-content factor with ordinary line exponents and realize
    the enlarged inducing data for the same lines when all moving lines are trivial.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourConclusionOfProposition45
  declarations:
  - ClassicalFPP.SectionFour.original_sectionFourConclusion
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# $G=\mathrm{Sp}(2n,\mathbb R)$

**Statement.** For $G=\mathrm{Sp}(2n,\mathbb R)$, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. Fix an integral lowest $K$-type $\delta$, use the positive system attached to its highest weight, and assume that the invariant Hermitian form is nondegenerate. Assume the supplied representation-theoretic inputs of Propositions 4.3, 4.5 and 4.10, the comparison of zero-content exponents, and the realization of the enlarged induction stated below. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof.**

1. Suppose that the given invariant Hermitian form is semidefinite on the first noncompact level. Rescale it to be positive there. The type C coroot calculation gives an absolute spectral gap $(\ell,h)$ of width greater than one. Choose the ordinary quotient supplied by [[node:classical_fpp.result_4_5|Proposition 4.5]] and let $E$ consist of its lines with exponent at least $h$.
2. If $E$ contains a sign line, apply [[node:classical_fpp.result_4_5|Proposition 4.5]]. Otherwise [[node:classical_fpp.result_4_3|Proposition 4.3]] gives an absolute split exponent at least $h$ on the zero-content factor. The assumed comparison of exponents shows $E\ne\varnothing$.
3. Every line in $E$ is then trivial. The assumed realization of the enlarged datum permits the application of [[node:classical_fpp.result_4_10|Proposition 4.10]]. The resulting opposite signs on the first noncompact level again contradict positivity. $\square$

**Scope.** The specialization invokes [[node:classical_fpp.result_4_5|Proposition 4.5]] and [[node:classical_fpp.result_4_10|Proposition 4.10]]. The remaining hypotheses identify the absolute real exponents of the selected zero-content factor with ordinary line exponents and realize the enlarged inducing data for the same lines when all moving lines are trivial.

**Existing declarations.** `ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeC_absoluteSpectralGap`.

**Direct dependencies.** [[node:classical_fpp.result_4_3|Proposition 4.3]], [[node:classical_fpp.result_4_5|Proposition 4.5]], [[node:classical_fpp.result_4_10|Proposition 4.10]], [[node:classical_fpp.classical_coroot_coordinates|Simple-coroot coordinates in types A, B, C and D]], [[node:classical_fpp.symplectic_spectral_gap|Spectral gaps and symplectic endpoint inequalities]].

[Paper, p. 16](../../../../paper/FPP_Classical_Revised.pdf#page=16) · [TeX source, line 875](../../../../paper/FPP_Classical_Revised.tex#L875).
