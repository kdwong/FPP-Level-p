---
id: classical_fpp.result_4_1
title: Lemma 4.1 — Projection of the split symplectic sites
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 12, Lemma 4.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The signed compact parameter is characterized by Euclidean projection onto the closed type C chamber.
    The content formula, existence, and uniqueness hold for every dominant integral weight, including rank
    zero, repeated sites, and zero sites.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourContents
  declarations:
  - ClassicalFPP.SectionFour.compactParameter_iff_signedContent
  - ClassicalFPP.SectionFour.existsUnique_compactParameter
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projection of the split symplectic sites

**Statement.** Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=U(n)$. Let $\mu$ be a lowest weight and $y_i=\mu_i+n+1-2i$. Take the sites to be $|y_i|$. Here $n_<(B)$ counts smaller sites with multiplicity and $t(B)$ is the multiplicity of $B$ minus one. Then the $i$th coordinate of $\lambda_a(\mu)$ is $c_i=\operatorname{sgn}(y_i)\max(0,|y_i|-1-n_<(|y_i|)-t(|y_i|)/2)$.

**Proof.**

1. Order the absolute sites as $b_1\geq\cdots\geq b_n$ and show $b_i-b_{i+2}\geq2$.
2. Project $(b_1-n,\ldots,b_n-1)$ onto the closed chamber by averaging equal-site pairs and truncating negative coordinates, then restore the original signs. $\square$

**Scope.** The signed compact parameter is characterized by Euclidean projection onto the closed type C chamber. The content formula, existence, and uniqueness hold for every dominant integral weight, including rank zero, repeated sites, and zero sites.

**Direct dependencies.** [[node:classical_fpp.section_four_proofs|Signed contents, central weights and local constants in Section 4]].

[Paper, p. 12](../../../../paper/FPP_Classical_Revised.pdf#page=12) · [TeX source, line 570](../../../../paper/FPP_Classical_Revised.tex#L570).
