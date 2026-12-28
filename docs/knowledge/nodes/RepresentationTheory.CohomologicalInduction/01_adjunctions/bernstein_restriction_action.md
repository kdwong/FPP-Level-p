---
id: classical_fpp.bernstein_restriction_action
title: Bernstein right multipliers and finite regular evaluation
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.bernstein_right_action
- classical_fpp.bernstein_tensor
- classical_fpp.pair_hecke_local_units
- classical_fpp.pair_hecke_reconstruction
- classical_fpp.pair_coinvariant_adjunction
source:
  spans:
  - artifact: proof-classicalfpp-bernsteincommonhom
    locator: line 129, ClassicalFPP.PairHecke.bernsteinHomEquivOfCommonUnit_postcomp
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairRestrictionAction
  - ClassicalFPP.PairCompactLocalUnit
  - ClassicalFPP.CompletedFiniteRestriction
  - ClassicalFPP.BernsteinFiniteHom
  - ClassicalFPP.BernsteinCommonHom
  declarations:
  - ClassicalFPP.PairHecke.rightEnvelopingQuotient_action
  - ClassicalFPP.PairHecke.rightCompactQuotient_action
  - ClassicalFPP.PairHecke.restrictionRightLinear_acts
  - ClassicalFPP.PairHecke.hasCommonCompactUnit_of_finiteDimensional
  - ClassicalFPP.PairHecke.hasCommonCompactUnit_trivialTensor
  - ClassicalFPP.PairHecke.finiteRegularHomEquiv_intertwines
  - ClassicalFPP.PairHecke.finiteRegularHomEquiv
  - ClassicalFPP.PairHecke.bernsteinFiniteHomEquiv
  - ClassicalFPP.PairHecke.bernsteinFiniteHomEquiv_apply
  - ClassicalFPP.PairHecke.bernsteinFiniteHomEquiv_precomp
  - ClassicalFPP.PairHecke.bernsteinHomEquivOfCommonUnit
  - ClassicalFPP.PairHecke.bernsteinHomEquivOfCommonUnit_precomp
  - ClassicalFPP.PairHecke.bernsteinHomEquivOfCommonUnit_postcomp
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Bernstein right multipliers and finite regular evaluation

**Statement.** Let $\mathcal H_K$ and $\mathcal H_H$ be the Hecke algebras of two algebraic pairs with the same Lie algebra and compact restriction from $K$ to $H$. For a module $Y$ of the larger pair, write $\pi_Y$ for its Hecke action and $\pi_{\operatorname{Res}Y}$ for the action on its ordinary restriction. If $R_a$ is the right Bernstein multiplier associated with $a\in\mathcal H_H$, then for every $k\in\mathcal H_K$ and every $y\in Y$,
$$
\pi_Y(R_a k)y=\pi_Y(k)\pi_{\operatorname{Res}Y}(a)y .
$$

If $Y$ is finite-dimensional, the map $y\mapsto[k\mapsto\pi_Y(k)y]$ is an isomorphism from $Y$ onto the space of equivariant maps from the regular left Hecke module to $Y$. The displayed multiplier identity makes this isomorphism equivariant for the ordinary restricted action. Consequently, for any algebraic module $X$ for the smaller pair and any finite-dimensional module $Y$ for the larger pair, the Bernstein functor $\Pi$ satisfies
$$
\operatorname{Hom}_{(\mathfrak g,K)}(\Pi X,Y) \cong \operatorname{Hom}_{(\mathfrak g,H)}(X,\operatorname{Res}Y),
$$
naturally in $X$. If $f\colon\Pi X\to Y$ corresponds to $g$, then $f(k\otimes x)=\pi_Y(k)g(x)$ for every $k\in\mathcal H_K$ and $x\in X$.

If a compact local identity fixes every vector of $Y$, the same identity fixes every vector of $W_{\mathrm{triv}}\otimes Y$ for any complex vector space $W$ with trivial pair action.

More generally, the regular-module identification and Bernstein reciprocity hold for any target $Y$ admitting a compact local identity that fixes its entire carrier. The reciprocity isomorphism is natural in $X$ and in such targets $Y$.

**Proof plan.**

1. For enveloping and compact right multipliers, choose a common compact local identity for $k$ and the relevant vectors in $Y$. On these vectors the multiplier then acts by right multiplication by an element of $\mathcal H_K$.
2. On a tensor representative of $a$, apply both multiplier identities. Corestriction of the coaction gives the ordinary restricted action on compact coefficients. Tensor representatives span, so linearity gives the identity for all $a$.
3. A finite basis of $Y$ admits one common compact local identity. For a regular-module map $f$, evaluate at this identity. A common right local identity for it and any given $k$ shows that the resulting vector determines $f(k)$.
4. Apply tensor–Hom reciprocity to the balanced tensor product defining $\Pi X$. The finite regular-module identification converts the resulting map into an equivariant map $X\to\operatorname{Res}Y$. The formula on pure tensors gives naturality under precomposition in $X$.
5. For each $w\in W$, the map $y\mapsto w\otimes y$ intertwines the pair actions. A compact local identity on $Y$ thus fixes every pure tensor, and those tensors span $W_{\mathrm{triv}}\otimes Y$.
6. The evaluations in steps 3 and 4 require a common compact local identity on the target. For postcomposition by an intertwiner $g:Y\to Y'$, evaluate on a compact local identity of $Y'$. The Hecke equivariance of $g$ shows that applying reciprocity after postcomposition by $g$ agrees with postcomposition by its ordinary restriction. $\square$

**Scope.** The multiplier formula holds for arbitrary targets. The regular-module identification and the displayed reciprocity isomorphism use a common compact local identity. [Januszewski, §1.4.2](https://arxiv.org/pdf/1604.04253)
