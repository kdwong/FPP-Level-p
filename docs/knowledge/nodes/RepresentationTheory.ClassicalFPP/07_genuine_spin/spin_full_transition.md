---
id: classical_fpp.spin_full_transition
title: Full-spin transitions with inducing-fibre projections
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_clifford_maps
- classical_fpp.spin_residual
- classical_fpp.compact_section_evaluation
source:
  spans:
  - artifact: proof-classicalfpp-spinfulltransition
    locator: line 83, ClassicalFPP.SpinClifford.fullEndSectionMap_ne_zero
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinFullTransition
  declarations:
  - ClassicalFPP.SpinClifford.coordinate_bijective
  - ClassicalFPP.SpinClifford.residualAxisEquiv
  - ClassicalFPP.SpinClifford.fullEndTransition_eq
  - ClassicalFPP.SpinClifford.fullEndSectionMap
  - ClassicalFPP.SpinClifford.fullEndSectionMap_leftSection
  - ClassicalFPP.SpinClifford.fullEndSectionMap_eq
  - ClassicalFPP.SpinClifford.fullEndSectionMap_evaluation
  - ClassicalFPP.SpinClifford.fullEndSectionMap_ne_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Full-spin transitions with inducing-fibre projections

**Statement.** Let $E=\mathbb R^n$ with $n>0$, fix a unit coordinate vector $e_0$, put $K=\operatorname{Spin}(E)$ and $M=\operatorname{Spin}(e_0^\perp)$, and let $X$ be a complex Clifford module with $c(v)^2=-\langle v,v\rangle$ and compact action $\mu$. Let $\sigma$ be an $M$-representation on $Y$ and let $\phi\in\operatorname{Hom}_M(X|_M,Y)$. Multiplication by $e_0$ is an invertible $M$-endomorphism of $X$. With $c_j=c(e_j)$ and $R_{ij}=-c_ic_j/2$, the complete end expression for every $x\in\mathbb C$ is

$$\left(x+\frac{n-1}{2}\right)\phi c_0-\sum_{j\ne0}\phi R_{0j}c_j=x\phi c_0.$$

Its Frobenius lift is $T_x(v)(k)=x\phi(c_0\mu(k^{-1})v)$, with $T_x=xT_1$. Evaluation at $1$ equals the displayed end expression. If $x\ne0$ and $\phi\ne0$, then $T_x\ne0$.

**Proof plan.**

1. The residual group fixes $e_0$, so Clifford covariance makes $c_0$ an intertwiner; its inverse is $-c_0$. Each summand satisfies $R_{0j}c_j=c_0/2$. Apply Frobenius reciprocity to $x\phi c_0$ and use invertibility to prove nonvanishing. $\square$

**Scope.** The inducing-fibre projection is arbitrary and need not be an isomorphism; the residual restriction may be reducible. This applies to the prescribed odd spin action through its proved Clifford extension. The actual parabolic differential identity, normalized intertwiner relation, and branching multiplicities remain outstanding.
