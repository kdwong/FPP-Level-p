---
id: classical_fpp.result_9_5
title: Lemma 9.5 — Tempered restriction and orientation parity
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.standard
- classical_fpp.gltransfer
- classical_fpp.forms
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 32–33, Lemma 9.5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Realize the disconnected group through its full Harish–Chandra pair and prove the index-two restriction
    and product statements for that category.
---

# Tempered restriction and orientation parity

**Statement.** Let $T$ be normalized tempered induction to $\mathrm{GL}(2a,\mathbb R)$ of $\boxtimes_{i=1}^aD_{l_i}$ on two-dimensional planes, $l_i\ge2$. Its restriction to the positive-determinant subgroup is the direct sum of precisely two inequivalent irreducibles, indexed by the parity of the number of negative plane orientations. Permuting two-dimensional planes preserves this parity. The analogous two-summand decomposition holds for a product of such tempered blocks restricted to the subgroup on which the product of determinants is positive.

**Proof plan.**

1. Use irreducibility of tempered induction for the full real general linear group. Restrict its inducing fiber to the product-positive Levi. Even simultaneous reflections have two orbits on the orientation choices. Since the parabolic meets both components, restriction commutes with induction from this subgroup.
2. Both induced summands are nonzero. Restriction of an irreducible unitary finite-length module to an index-two normal subgroup has at most two simple summands. If two equivalent copies occurred, the nonidentity component would produce a proper invariant subspace by diagonalizing its intertwiner on the multiplicity space, after scalar normalization. The block swap has determinant $(-1)^{2\cdot2}=1$.

**Verification required.** Realize the disconnected group through its full Harish–Chandra pair and prove the index-two restriction and product statements for that category.

**Direct dependencies.** [[node:classical_fpp.standard|Normalized induced modules in the compact picture]], [[node:classical_fpp.gltransfer|General linear transfer and tempered irreducibility]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]].

Proposed declaration · `ClassicalFPP.spinTemperedOrientationParity`. The Lean proof is outstanding.

Manuscript pp. 32–33. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-5).
