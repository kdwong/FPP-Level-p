---
id: classical_fpp.symplectic_spectral_gap
title: Spectral gaps and symplectic endpoint inequalities
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.classical_coroot_coordinates
source:
  spans:
  - artifact: classical-fpp-revised
    locator: §2.1, p. 3
  - artifact: classical-fpp-revised
    locator: Equation (4.1) and Lemma 4.2, pp. 8–9
  - artifact: classical-fpp-revised
    locator: Proposition 5.3 and the proof of Theorem 1.1 for Sp(p,q), pp. 15–16
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SymplecticSpectralGap
  declarations:
  - ClassicalFPP.AbsoluteSpectralGap
  - ClassicalFPP.PositiveCartan.DominantRealParameter.exists_typeC_absoluteSpectralGap
  - ClassicalFPP.AbsoluteSpectralGap.quaternionic_weight_zero
  - ClassicalFPP.AbsoluteSpectralGap.quaternionic_weight_one
  - ClassicalFPP.quaternionic_exchange_bounds
  - ClassicalFPP.splitSymplecticContent
  - ClassicalFPP.splitSymplecticContent_junction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Spectral gaps and symplectic endpoint inequalities

**Definition.** An absolute spectral gap of a set $S$ of coordinate magnitudes is an interval $(\ell,h)$ satisfying $0\le\ell$, $\ell+1<h$, $h\in S$, and $S\cap(\ell,h)=\varnothing$.

**Statement.** Let $\Lambda$ be a dominant real parameter of type $C_n$, $n\ge1$, outside the fundamental parallelepiped. Its simple-coroot pairings admit coordinates $a_1\ge\cdots\ge a_n\ge0$ in which the pairings are $a_i-a_{i+1}$ for $i<n$ and $a_n$ at the final root. The set $\{a_1,\dots,a_n\}$ has an absolute spectral gap.

For any absolute spectral gap $(\ell,h)$ of $S$ and real $x$, the two implications for a moving quaternionic line are

$$
\begin{aligned}
h\le x+\tfrac12,\quad |x-\tfrac12|\in S
   &\implies x>\ell+\tfrac32,\\
h\le x+1,\quad |x-1|\in S
   &\implies x>\max(\ell,\tfrac12).
\end{aligned}
$$

If $|y|+\gamma\le\ell$ and $x>\ell+c$ for real $y,\gamma,c$, then for every $v\ge0$,
$$
\min(x+v-y,x+v+y)>c+\gamma.
$$

For a finite multiset $T$ of nonnegative integer sites and an integer $t\ge0$, let $N_{<}(t)$ count its elements below $t$ with multiplicity, and put $d(t)=\max(\operatorname{mult}_T(t)-1,0)$. Define
$$
C_T(t)=\max(0,t-1-N_{<}(t)-d(t)/2).
$$
Then $C_T(b)+C_T(e)\le b+e-1$ for all integers $b\ge1$ and $e\ge0$. At a split symplectic junction with signed sites $b,-e$, the right-hand side is the adjacent compact-weight difference plus one.

**Proof.** The type $C$ coroot-coordinate theorem gives the indicated coordinates. Some adjacent difference or the last coordinate exceeds one. In the first case take the interval $(a_{i+1},a_i)$, and in the second take $(0,a_n)$. The ordering excludes all coordinates from the open interval.

For the first quaternionic implication, $x+\tfrac12\ge h>\ell+1$ gives $x-\tfrac12>\ell$. Thus $|x-\tfrac12|=x-\tfrac12\ge h$, whence $x>\ell+\tfrac32$. For the second, $x+1\ge h>\ell+1$ gives $x>\ell$. If $x\le\tfrac12$, then $\ell<x\le1-x<h$. This contradicts $|x-1|\in S$. The exchange inequality follows from $x+v\pm y\ge x-|y|>c+\gamma$.

Finally, both terms subtracted from $t-1$ in the definition of $C_T(t)$ are nonnegative. Hence $C_T(b)\le b-1$ for $b\ge1$ and $C_T(e)\le e$ for $e\ge0$. Adding proves the junction estimate. $\square$

**Scope.** The type $C$ assertion uses a supplied Cartan-type identification. The remaining assertions prove the junction estimate in [Lemma 4.2](../../paper/04.md#result-4-2) and the moving-line endpoint and exchange inequalities used in [Proposition 5.3](../../paper/05.md#result-5-3). These include equal junction sites, a zero lower site, and either sign of a fixed exponent. The representation-theoretic determination of the inducing data, the intertwining operators on compact types, and transfer to the ambient representation require separate results.
