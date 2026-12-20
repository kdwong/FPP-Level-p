---
id: classical_fpp.result_7_4
title: Lemma 7.4 — Plane-exchange and isotropic two-plane end constants
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_9
- classical_fpp.spin_genuine_norms
- classical_fpp.spin_inducing_circle
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 26, Lemma 7.4
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Existing spin norm identities supply local estimates. The compact branching list and normalization
    of the actual exchanges must also be identified.
---

# Plane-exchange and isotropic two-plane end constants

**Statement.** For two real discrete series planes $D_L|\det|^x,D_K|\det|^y$ of lowest circle degrees $L\geq K\geq2$, the transition $(L,K)\to(L+1,K-1)$ has parameter $u=x-y$ and constant $\kappa=(L-K+2)/2$. Negate both second coordinates for the opposite orientation. The operators normalized on the lowest local type in opposite orders are inverse there for all real $u$. For the isotropic two-plane end of $\mathrm{Spin}_0(2,2b+1)$ and $2\leq k\leq2b+1$, the transition $(k-1/2,S)\to(k+1/2,S)$, with $S$ odd spin, has parameter $x$ and constant $k/2$.

**Proof plan.**

1. On the two-plane Grassmannian, compute the projected multiplier using the two $\mathrm{SU}(2)$ weights and evaluate the compact Casimir difference. Prove the multiplication coefficient is nonzero.
2. Establish lowestness and multiplicity one at the end. In the infinitesimal action sum the paired compact rotations, the split plane with half-density, and all residual axes to obtain $x+k/2$.

**Verification required.** Existing spin norm identities supply local estimates. The compact branching list and normalization of the actual exchanges must also be identified.

**Existing declarations.** `ClassicalFPP.SpinClifford.genuine_twoPlane_norm_of_product_occurrence`.

**Direct dependencies.** [[node:classical_fpp.result_3_6|Lemma 3.6]], [[node:classical_fpp.result_3_7|Lemma 3.7]], [[node:classical_fpp.result_3_9|Lemma 3.9]], [[node:classical_fpp.spin_genuine_norms|Genuine compact Spin weights and shifted-norm bounds]], [[node:classical_fpp.spin_inducing_circle|The inducing-circle identity from an original compact occurrence]].

[Paper, p. 26](../../../../paper/FPP_Classical_Revised.pdf#page=26) · [TeX source, line 1421](../../../../paper/FPP_Classical_Revised.tex#L1421).
