---
id: classical_fpp.result_3_10
title: Lemma 3.10 — The selected tempered summand
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.compact
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 10, Lemma 3.10
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Multiplicity one selects the summand. Preservation by convergent integral expressions extends to
    regular meromorphic values. The particular inducing and integral expressions must be identified.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeSelection
  - ClassicalFPP.SectionThreeIntegralNaturality
  declarations:
  - ClassicalFPP.SectionThree.selected_tempered_index_fixed
  - ClassicalFPP.SectionThree.meromorphic_naturality_of_convergent_integrals
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The selected tempered summand

**Statement.** If the prescribed lowest type $U$ occurs once in the induction $S$, exactly one irreducible summand of a tempered induction in its inducing data contributes $U$. This selection is fixed for fixed tempered data. Natural parabolic operators restrict to the selected induced summand.

**Proof.**

1. Write $T=\bigoplus_\eta T_\eta$ for the finite unitary decomposition and $I(T_\eta)$ for induction with $T_\eta$ in that factor. Exact compact multiplicities give $$1=[S:U]=\sum_\eta [I(T_\eta):U],\qquad [I(T_\eta):U]\in\mathbb Z_{\ge0}.$$ Thus $[I(T_\eta):U]=\delta_{\eta,\eta_0}$ for a unique $\eta_0$. Real twists on the other factors preserve these integers. The intertwining integrals preserve the selected summand on the convergence domain, hence meromorphically. $\square$

**Scope.** Multiplicity one selects the summand. Preservation by convergent integral expressions extends to regular meromorphic values. The particular inducing and integral expressions must be identified.

**Existing declarations.** `ClassicalFPP.SectionThree.selected_tempered_index_fixed`, `ClassicalFPP.SectionThree.meromorphic_naturality_of_convergent_integrals`.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 10](../../../../paper/FPP_Classical_Revised.pdf#page=10) · [TeX source, line 481](../../../../paper/FPP_Classical_Revised.tex#L481).
