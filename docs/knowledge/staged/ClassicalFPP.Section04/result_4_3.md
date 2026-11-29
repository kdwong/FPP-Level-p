---
id: classical_fpp.result_4_3
title: Theorem 4.3 — Connected noncompact real forms of type A
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_3_1
- classical_fpp.result_4_2
- classical_fpp.unitary
- classical_fpp.cohom
- classical_fpp.branching
- classical_fpp.classical
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 12, Theorem 4.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The restriction argument must locate a negative vector in the chosen $SL(2m,\mathbb R)$ constituent with
    its own lowest type. The union of the two orientation summands is insufficient.
---

# Connected noncompact real forms of type A

**Statement.** For $SL(N,\mathbb R)$, $SU(p,q)$ and $SU^*(2n)$, every irreducible Hermitian module of real infinitesimal character outside the fundamental parallelepiped and without a proper weakly good realization has both signs on the sum of its lowest and first-level compact isotypic subspaces.

**Proof plan.**

1. Extend an $SU(p,q)$-module by a compatible central circle character to $U(p,q)$, apply Wong's fundamental theorem and the separation argument of his §7, then restrict. For $SU^*(2n)$ extend by positive scalars to $GL(n,\mathbb H)$. For odd $N$ use $GL(N,\mathbb R)=\mathbb R^\times\times SL(N,\mathbb R)$, and for $N=2$ use $SL(2,\mathbb R)\simeq SU(1,1)$.
2. For even $N=2m\ge4$ extend first to $GL(N,\mathbb R)^+$. Write $Z$ for the resulting module of the positive-determinant subgroup and let $r$ be a reflection. If $Z^r\simeq Z$, choose an extension to the full general linear group; its restriction is $Z$. Otherwise induction from the index-two subgroup is irreducible and its restriction is $Z\oplus Z^r$. Given a proper weakly good realization upstairs, decompose its restriction by the compact double cosets and the irreducible restrictions of the Levi data. Every resulting induction satisfies the conjugate nonnegative shifted inequalities and is irreducible or zero. Since the restriction contains $Z$, a nonzero summand is isomorphic to $Z$. The nilradical remains nonzero after passing to the determinant-one Lie algebra; removing the central scalar direction gives the excluded proper weakly good realization.
3. In the extension case a reversal of the chosen form by $r$ already gives opposite lowest signs; otherwise restrict [[node:classical_fpp.result_4_2|Proposition 4.2]]. In the induced case use conjugate forms, determinant-twist invariance, equality of parity exponent lists, and the opposite signed $SO(2m)$ lowest types. A real-factor witness restricts irreducibly and is exchanged trivially in isomorphism class.
4. For a complex-factor witness distinguish orientation using the torus weights of discrete planes and paired limits. Only even sign changes are available in the chosen orientation. The maximum of the sum of coordinates in the wrongly signed compact type is below the sum of the required lowest plane weights. The permitted signed constituent has the opposite sign to its own lowest type and occurs by the signed Pieri rule.

**Verification required.** The restriction argument must locate a negative vector in the chosen $SL(2m,\mathbb R)$ constituent with its own lowest type. The union of the two orientation summands is insufficient.

**Direct dependencies.** [[node:classical_fpp.result_3_1|External theorem 3.1]], [[node:classical_fpp.result_4_2|Proposition 4.2]], [[node:classical_fpp.unitary|Directional signatures for unitary groups]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]].

Proposed declaration · `ClassicalFPP.type_a_real_forms_first_level`. The Lean proof is outstanding.

Manuscript pp. 12. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/04.md#result-4-3).
