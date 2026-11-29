---
id: classical_fpp.result_8_4
title: Proposition 8.4 — Deformation for integral orthogonal representations
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.result_8_3
- classical_fpp.result_2_8
- classical_fpp.result_6_3
- classical_fpp.branching
- classical_fpp.forms
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 26–27, Proposition 8.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Construct the harmonic column map on the actual signed representation. At even middle height explicitly
    verify dominance for the lowered terminal unit, including the circle case.
---

# Deformation for integral orthogonal representations

**Statement.** In the setting of 8.3 let $U$ be the specified lowest type of a Hermitian selected quotient. Choose nonnegative exponents and a nonempty set $I$ of real lines. In odd split rank ($d=0$, $c$ odd) keep one zero line fixed. Suppose $x_i>d/2$ if $d>0$, $x_i+x_{i'}>1$ for distinct moving lines, $x_i-z>1$ for every fixed line exponent $z$, and $x_i-y_a>(l_a+1)/2$ for every discrete-series plane. Some constituent of $U\otimes\mathfrak p_{\rm res}$, belonging to the ambient bottom layer, has a vector of sign opposite to $U$.

**Proof plan.**

1. Move $x_i$ to $x_i+v$ for $i\in I$. Contract the first column when $I\cap S\ne\varnothing$ and wedge otherwise. Orthogonal large-row axes give nonvanishing after projection. Under complementation the first-column height $h=r+j$ changes to $c-h$, and $h\pm1$ to $c-h\mp1$. Wedging from $h=c/2$ in even dimension lowers the final unit to zero after duality. At maximal odd height it leaves the small-row weight unchanged. Prove compact dominance and ambient tensor occurrence.
2. Use the Schur weight bound for both determinant extensions. Every exterior odd axis costs at least one degree, each exterior plane at least $l_a$, and the large-row defining factor supplies at most one. Thus a two-line exchange has angular degree at most $2$, and a line–plane exchange degree $l_a$ or $l_a+1$. At an end the linear-to-constant relative scalar is $(d/2-x)/(d/2+x)$ on the linear type when normalized on constants.
3. In odd–odd signature reflect an unpaired large-row axis, or the axis of the fixed zero line in the split case. Its automorphism differs from $\theta$ by compact conjugation and preserves the data; the split reflection interchanges the two terminal simple roots. Apply 2.8 after confirming every complementary factor is injective on the indicated local types.

**Verification required.** Construct the harmonic column map on the actual signed representation. At even middle height explicitly verify dominance for the lowered terminal unit, including the circle case.

**Direct dependencies.** [[node:classical_fpp.result_8_3|Lemma 8.3]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.result_6_3|Lemma 6.3]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]].

Proposed declaration · `ClassicalFPP.orthogonalIntegralMovingLines`. The Lean proof is outstanding.

Manuscript pp. 26–27. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/08.md#result-8-4).
