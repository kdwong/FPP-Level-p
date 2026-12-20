---
id: classical_fpp.result_6_case
title: Conclusion 6.case — $G=\mathrm{SO}_0(P,Q)$ and its inflated nongenuine spin modules
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_3_5
- classical_fpp.result_6_1
- classical_fpp.result_6_2
- classical_fpp.result_6_3
- classical_fpp.result_6_4
- classical_fpp.result_10_1
- classical_fpp.classical_coroot_coordinates
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 23, conclusion of Section 6
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The residual spectrum gives a nonempty set of moving lines once the plane endpoints are low; the
    fixed-string, ordinary-gap, and numerical terminal alternatives are proved. Their identification with the
    original infinitesimal character, the proper good-range alternative, the unitary exclusions, and the representation-theoretic
    assertions of Proposition 6.4 remain open.
---

# $G=\mathrm{SO}_0(P,Q)$ and its inflated nongenuine spin modules

**Statement.** For $G=\mathrm{SO}_0(P,Q)$ and its inflated nongenuine spin modules, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof plan.**

1. At an ordinary gap, [[node:classical_fpp.result_3_4|Lemma 3.4]] gives proper good-range induction unless a zero-block line moves. For exponents $x_i,x_{i'}$ of distinct moving lines, a fixed line exponent $z$, and a plane of degree $l_a$ and exponent $y_a$, [[node:classical_fpp.result_6_4|Proposition 6.4]] uses $$x_i+x_{i'}>1,\qquad x_i-z>1,\qquad x_i-y_a>(l_a+1)/2.$$ The end requires $x_i>d/2$ if the residual signature difference $d$ is positive.
2. At a type $D$ terminal violation, a zero gives an ordinary gap. Otherwise the residual lines all move, or terminal separation applies. At a type $B$ terminal violation, exclude the balanced content-$1/2$ block or reduce to $d=1$ with all lines moving.

**Verification required.** The residual spectrum gives a nonempty set of moving lines once the plane endpoints are low; the fixed-string, ordinary-gap, and numerical terminal alternatives are proved. Their identification with the original infinitesimal character, the proper good-range alternative, the unitary exclusions, and the representation-theoretic assertions of [[node:classical_fpp.result_6_4|Proposition 6.4]] remain open.

**Existing declarations.** `ClassicalFPP.SectionSix.fixed_string_bound`, `ClassicalFPP.SectionSix.exists_moving_line`, `ClassicalFPP.SectionSix.fixed_line_bound`, `ClassicalFPP.SectionSix.ordinary_gap_bounds`, `ClassicalFPP.SectionSix.typeB_residual_difference`, `ClassicalFPP.SectionSix.typeD_residual_difference`.

**Direct dependencies.** [[node:classical_fpp.result_3_3|Lemma 3.3]], [[node:classical_fpp.result_3_4|Lemma 3.4]], [[node:classical_fpp.result_3_5|Lemma 3.5]], [[node:classical_fpp.result_6_1|Lemma 6.1]], [[node:classical_fpp.result_6_2|Proposition 6.2]], [[node:classical_fpp.result_6_3|Lemma 6.3]], [[node:classical_fpp.result_6_4|Proposition 6.4]], [[node:classical_fpp.result_10_1|Lemma 10.1]], [[node:classical_fpp.classical_coroot_coordinates|Simple-coroot coordinates in types A, B, C and D]], [[node:classical_fpp.section_six_proofs|Orthogonal contents, residual compact rows and exterior operations in Section 6]].

[Paper, p. 23](../../../../paper/FPP_Classical_Revised.pdf#page=23) · [TeX source, line 1276](../../../../paper/FPP_Classical_Revised.tex#L1276).
