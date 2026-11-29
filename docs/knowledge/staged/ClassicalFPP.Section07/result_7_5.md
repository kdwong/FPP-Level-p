---
id: classical_fpp.result_7_5
title: Corollary 7.5 — The spherical first noncompact type for quaternionic symplectic groups
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_7_3
- classical_fpp.level
- classical_fpp.character
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 23, Corollary 7.5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Use Proposition 7.3 directly, since the hypotheses of Theorem 7.4 include exclusion of proper weakly good
    realizations.
---

# The spherical first noncompact type for quaternionic symplectic groups

**Statement.** Let $X$ be an irreducible spherical $\mathrm{Sp}(p,q)$-module with real infinitesimal character outside the fundamental parallelepiped. Its invariant Hermitian form normalized positively on the spherical line has a negative vector on $X[E\boxtimes F]$, where $E,F$ are the compact defining modules. The assertion holds for every such spherical module, including those admitting a proper weakly good realization.

**Proof plan.**

1. Take the whole group as the residual factor. All paired compact weights equal zero. The fixed coordinates $1,\ldots,m$, $m=|p-q|$, together with zero lie below the selected gap. The two absolute coordinates of each pair $x\pm1/2$ differ by at most one and therefore lie on the same side.
2. Move every upper pair. [[node:classical_fpp.result_7_3|Proposition 7.3]] applies with $U=1$, and $U\otimes\mathfrak p=E\boxtimes F$ has just this one irreducible constituent.

**Verification required.** Use [[node:classical_fpp.result_7_3|Proposition 7.3]] directly, since the hypotheses of [[node:classical_fpp.result_7_4|Theorem 7.4]] include exclusion of proper weakly good realizations.

**Direct dependencies.** [[node:classical_fpp.result_7_3|Proposition 7.3]], [[node:classical_fpp.level|All lowest types and their first noncompact level]], [[node:classical_fpp.character|Real infinitesimal character]].

Proposed declaration · `ClassicalFPP.quaternionicSymplectic_spherical_definingProduct_negative`. The Lean proof is outstanding.

Manuscript pp. 23. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/07.md#result-7-5).
