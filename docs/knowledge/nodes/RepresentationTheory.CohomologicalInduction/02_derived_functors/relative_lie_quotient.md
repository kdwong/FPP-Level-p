---
id: classical_fpp.relative_lie_quotient
title: The relative cochain differential in quotient coordinates
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_lie_cohomology
source:
  spans:
  - artifact: proof-classicalfpp-relativeliequotient
    locator: line 90, ClassicalFPP.LieCochain.quotientDifferential_apply
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativeLieQuotient
  declarations:
  - ClassicalFPP.LieCochain.horizontal_apply_eq_zero
  - ClassicalFPP.LieCochain.horizontalQuotientEquiv
  - ClassicalFPP.LieCochain.quotientBracket
  - ClassicalFPP.LieCochain.quotientDifferential_apply
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The relative cochain differential in quotient coordinates

**Statement.** Let $W,V$ be complex vector spaces, $H\subseteq W$ a subspace, and $q:W\to W/H$ the quotient. Pullback along $q$ identifies $\operatorname{Alt}^n(W/H,V)$ with the horizontal cochains on $W$, namely the alternating cochains vanishing upon insertion of an element of $H$. Suppose that $W$ carries a skew bilinear bracket $b$ and a coefficient action $\rho$, and choose a linear section $s:W/H\to W$ of $q$. If $f$ is a cochain on $W/H$, evaluating $d(q^*f)$ on lifted arguments $s(x_i)$ gives the same signed formula on $f$ with action $\rho\circ s$ and bracket
$$
 b_s(x,y)=q(b(s(x),s(y))).
$$

**Proof plan.**

1. Alternation makes the vanishing upon insertion independent of the insertion position. Multilinearity then makes the value independent of the lifts of all quotient arguments.
2. The lift supplied by any linear section therefore gives the inverse of pullback. Evaluation of each term of the differential on the lifted arguments gives the formula, using $q\circ s=\operatorname{id}$. $\square$

**Scope.** The quotient formula applies to the underlying vector spaces. In the relative complex, restrict to the invariant horizontal cochains. The projected bracket itself can be taken directly from a linear complement. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
