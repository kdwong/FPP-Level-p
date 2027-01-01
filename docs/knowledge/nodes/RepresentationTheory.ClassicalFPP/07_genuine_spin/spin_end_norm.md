---
id: classical_fpp.spin_end_norm
title: The numerical norm bound at the two-plane spin end
kind: lemma
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_plane_action
source:
  spans:
  - artifact: proof-classicalfpp-spinendnorm
    locator: line 37, ClassicalFPP.SpinClifford.twoPlane_end_norm_excess_eq_zero_iff
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinEndNorm
  declarations:
  - ClassicalFPP.SpinClifford.twoPlane_end_norm_excess_nonneg
  - ClassicalFPP.SpinClifford.twoPlane_end_norm_minimum
  - ClassicalFPP.SpinClifford.twoPlane_end_norm_excess_eq_zero_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The numerical norm bound at the two-plane spin end

**Lemma.** Let $b\ge1$ and $a\ge0$ be integers, and let $q\in\mathbb R$ satisfy $0\le q\le2b+\tfrac12$. Define

```math
\Delta_b(a,q)=a(4b-1+a)+\max(q-a,0)^2-q^2.
```

Then $\Delta_b(a,q)\ge0$, and

```math
\Delta_b(a,q)=0\quad\Longleftrightarrow\quad
a=0\ \text{or}\ (a=1\ \text{and}\ q=2b+\tfrac12).
```

In particular, for every integer $k$ with $2\le k\le2b+1$,

```math
\left(k-\tfrac12\right)^2
\le a(4b-1+a)+\max\left(k-\tfrac12-a,0\right)^2.
```

**Proof.** If $a=0$, the assertion is immediate. Suppose that $a\ge1$. If $q\ge a$, then

```math
\Delta_b(a,q)=a(4b-1+2a-2q)\ge2a(a-1)\ge0.
```

Equality forces $a=1$ and $q=2b+\tfrac12$, and these values give equality. If $q<a$, then $q^2<a^2$, so

```math
\Delta_b(a,q)>a(4b-1)>0.
```

The last inequality follows by taking $q=k-\tfrac12$. $\square$

**Scope.** This proves the numerical inequality used in the shifted-norm comparison. Establishing the corresponding lower bound for every occurring compact type remains a separate representation-theoretic assertion. The endpoint permits equality in the numerical bound at $a=1$ as well as $a=0$.
