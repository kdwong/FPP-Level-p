---
id: classical_fpp.result_8_1
title: Lemma 8.1 — Compact contents for an orthogonal pair
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section08
topics:
- ClassicalFPP.Section08
uses:
- classical_fpp.roots
- classical_fpp.classical
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 23–24, Lemma 8.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Prove the chamber projection on both lattices, including tied terminal entries and the extra coordinate.
---

# Compact contents for an orthogonal pair

**Statement.** Write $P=2a+\epsilon$, $Q=2b+\delta$. For dominant compact rows $(\alpha\mid\beta)$, both integral or both half-integral and oriented with nonnegative terminal entries, form the sites $y_i=\alpha_i+2(a-i)+\epsilon$ and $z_j=\beta_j+2(b-j)+\delta$. If $n_<(B)$ counts smaller compact sites with multiplicity and $t(B)$ is the multiplicity of $B$ minus one, the projected content at $B$ is $\max(0,B-(\epsilon+\delta)/2-n_<(B)-t(B)/2)$. The extra real coordinate in odd–odd signature has content zero. Positive intervals give unitary data up to a common twist. Content gaps greater than one force strictness across each compact-row boundary.

**Proof plan.**

1. Order all sites, append zero in odd–odd signature, subtract the orthogonal $\rho$, and project to the dominant chamber. Show that averaging ties suffices before truncation, also at the type-$D$ fork.
2. Compare compact half-sums and noncompact shifts with the unitary Levi. Equal consecutive entries in one row have sites two apart and projected contents at distance at most one.

**Verification required.** Prove the chamber projection on both lattices, including tied terminal entries and the extra coordinate.

**Direct dependencies.** [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.orthogonalCompactContentProjection`. The Lean proof is outstanding.

Manuscript pp. 23–24. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/08.md#result-8-1).
