---
id: classical_fpp.hermitian_signature_positivity
title: Positivity from the signature on each orthogonal summand
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1 and the normalization in Hypothesis 2.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SignatureCharacterTransfer
  - ClassicalFPP.HermitianSignature
  declarations:
  - ClassicalFPP.signature_component_ne_zero_of_independent
  - ClassicalFPP.linearIndependent_characters_of_lowest_types
  - ClassicalFPP.HermitianSignatureDecomposition
  - ClassicalFPP.HermitianSignatureDecomposition.positive_of_signature_eq
  - ClassicalFPP.positiveDefinite_of_orthogonalDirectSum
  - ClassicalFPP.positiveDefinite_of_signature_eq_dimension
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positivity from the signature on each orthogonal summand

**Statement.** Let a complex vector space $V$ be the algebraic direct sum of pairwise orthogonal finite-dimensional subspaces $V_i$ for a Hermitian form $b$. For each $i$, suppose $V_i=V_i^+\oplus V_i^-$ is an orthogonal decomposition into a positive and a negative definite subspace. Write $p_i=\dim_{\mathbb C}V_i^+$ and $q_i=\dim_{\mathbb C}V_i^-$. The signature identity gives
$$
p_i-q_i=\dim_{\mathbb C}V_i=p_i+q_i\quad(i\in I)
\quad\Longrightarrow\quad q_i=0\quad(i\in I),\qquad b|_V>0 .
$$

**Proof plan.**

1. Since $p_i+q_i=\dim_{\mathbb C}V_i$, the signature equality implies $q_i=0$, and $b$ is positive definite on $V_i$.
2. A vector $v$ has only finitely many nonzero components $v_i$, and orthogonality gives $b(v,v)=\sum_i b(v_i,v_i)$. The sum is strictly positive whenever $v\ne0$.
3. If the combination in the independent family vanished, each of its coefficients would be zero. The original combination would then vanish as well.
4. To prove independence under the lowest-type criterion, choose a term of least lowest-type norm among the terms with nonzero coefficient. Evaluating at its distinguished multiplicity-one type gives its coefficient, since every other term of greater or equal norm has multiplicity zero there. $\square$

**Scope.** When the summands are compact isotypic spaces, this is the last algebraic step once the signature and ordinary characters agree. Computing those characters for the induced form is a separate assertion. [Knapp–Vogan, Chapter IX, §§2–5](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Front.pdf)

If a finite integer combination of compact characters is nonzero, then the combination with the same coefficients in any linearly independent family of characters is also nonzero. A family is linearly independent if each character has a distinguished type of multiplicity one that is absent in every other character whose distinguished type has greater or equal norm.
