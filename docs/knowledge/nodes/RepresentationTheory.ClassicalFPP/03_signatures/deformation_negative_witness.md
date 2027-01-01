---
id: classical_fpp.deformation_negative_witness
title: A negative vector at zero in a family of forms
kind: lemma
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.matrix
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 19, Theorem 3.12
lean:
  repository: fpp
  modules:
  - ClassicalFPP.DeformationNegativeWitness
  declarations:
  - ClassicalFPP.exists_negative_at_zero_of_polynomial_diagonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A negative vector at zero in a family of forms

**Statement.** For $t\ge0$ let $Q_t$ be a real quadratic form on a finite-dimensional real vector space $E_t$, and let $n_-(Q_t)$ denote its negative index. Suppose
```math
n_-(Q_t)=n_-(Q_0),\qquad Q_t(w_t)=p(t)\quad(t\ge0)
```
for vectors $w_t\in E_t$ and a real polynomial $p$ of positive degree with negative leading coefficient. Then $n_-(Q_0)>0$, so there is $v\in E_0$ with $Q_0(v)<0$.

**Proof.** For sufficiently large $t$ the polynomial is negative. At such a $t$, the line spanned by $w_t$ is negative definite. The negative index of $Q_t$ is therefore positive, as is the negative index of $Q_0$. Any nonzero vector in a negative definite subspace of $Q_0$ has the required property. $\square$

**Scope.** The polynomial argument supplies the negative value for large parameter. [Theorem 3.12](../../../paper/03.md#L142) uses constancy of the negative index on the selected Hermitian quotient to obtain a negative vector at zero. The ambient assertion also uses equation (4) and the bottom-layer comparison.
