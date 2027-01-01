---
id: classical_fpp.bernstein_tensor
title: Degree-zero Bernstein induction over the Hecke algebra
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.bernstein_right_action
- classical_fpp.pair_hecke_multipliers
- classical_fpp.pair_hecke_local_units
- classical_fpp.balanced_tensor
- classical_fpp.pair_hecke_algebra
- classical_fpp.compact_hecke_comodule
- classical_fpp.pair_hecke_reconstruction
source:
  spans:
  - artifact: proof-classicalfpp-bernsteinliecomparison
    locator: line 149, ClassicalFPP.PairHecke.compactLieBernsteinEvaluation
lean:
  repository: fpp
  modules:
  - SharedGK.HeckeAlgebras.HeckeRightAction
  - ClassicalFPP.BernsteinTensor
  - ClassicalFPP.BernsteinCompact
  - ClassicalFPP.BernsteinFunctor
  - ClassicalFPP.BernsteinCompactGeneration
  - ClassicalFPP.BernsteinRightEvaluation
  - ClassicalFPP.BernsteinLieComparison
  declarations:
  - ClassicalFPP.PairHecke.restrictionRightLinear_left
  - ClassicalFPP.PairHecke.bernsteinCarrier
  - ClassicalFPP.PairHecke.bernsteinAction_tmul
  - ClassicalFPP.PairHecke.bernstein_localUnit
  - ClassicalFPP.PairHecke.bernsteinMap_intertwines
  - ClassicalFPP.PairHecke.bernsteinCoaction
  - ClassicalFPP.PairHecke.bernsteinGKModule
  - ClassicalFPP.PairHecke.bernsteinMap_pairIntertwines
  - ClassicalFPP.PairHecke.bernsteinMap_id
  - ClassicalFPP.PairHecke.bernsteinMap_comp
  - ClassicalFPP.PairHecke.bernsteinFunctor_additive
  - ClassicalFPP.PairHecke.bernsteinFunctor
  - ClassicalFPP.PairHecke.bernsteinTmul_rightEnveloping
  - ClassicalFPP.PairHecke.bernsteinTmulLinear
  - ClassicalFPP.PairHecke.bernsteinTmulLinear_apply
  - ClassicalFPP.PairHecke.bernsteinTmul_rightCompact
  - ClassicalFPP.PairHecke.bernsteinCompactGenerator_surjective
  - ClassicalFPP.PairHecke.bernsteinCompactGenerator_natural
  - ClassicalFPP.PairHecke.weakRightEvaluation
  - ClassicalFPP.PairHecke.weakRightEvaluation_rightTensorEquiv_tmul
  - ClassicalFPP.PairHecke.weakRightEvaluation_rightEnveloping
  - ClassicalFPP.PairHecke.rightEvaluation
  - ClassicalFPP.PairHecke.rightEvaluation_rightEnveloping
  - ClassicalFPP.PairHecke.bernsteinEvaluation_balanced
  - ClassicalFPP.PairHecke.bernsteinEvaluationLift
  - ClassicalFPP.PairHecke.bernsteinEvaluationLift_tmul
  - ClassicalFPP.PairHecke.compactLieBernsteinEvaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Degree-zero Bernstein induction over the Hecke algebra

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs satisfying the hypotheses for the right Hecke action under compact restriction. Write $A=\mathcal R(\mathfrak g,K)$ and $B=\mathcal R(\mathfrak g,H)$ for their Hecke algebras. For a $(\mathfrak g,H)$-module $X$, equip $X$ with its left $B$-action. The tensor product $A\otimes_B X$ is the quotient of $A\otimes_{\mathbb C} X$ by the span of $(x\cdot b)\otimes z-x\otimes(bz)$ for $x\in A$, $b\in B$, and $z\in X$. Then $A$ acts by left multiplication on the first factor. For each vector of the quotient, the compact local identities act as the identity for all sufficiently large finite sets of compact coalgebra summands. If $f:X\to Y$ intertwines both actions of the pair, the rule $[x\otimes z]\mapsto[x\otimes f(z)]$ defines an $A$-linear map. These maps preserve identities and composition. The compact local identities give the induced space its canonical rational compact coaction. The recovered actions make it an algebraic pair module, and the indicated maps intertwine its pair actions.

**Proof plan.**

1. The right enveloping and right convolution operators commute with left multiplication on $A$. Applying these two identities to each ordered tensor proves that the right $B$-action commutes with left multiplication. Thus the relations defining the balanced tensor product are preserved by each left multiplication operator.
2. A compact local identity fixes any finite set of first factors once its support is sufficiently large. Every element of the balanced tensor product is a finite sum of pure tensors, so the same assertion follows for its left action.
3. An intertwiner of pair modules intertwines their $B$-actions. The tensor of the identity and the intertwiner respects the balancing relations. Its commutation with the left action and the identities for composition and identity maps follow on pure tensors. $\square$

**Scope.** The construction gives the additive Bernstein functor between the categories of algebraic pair modules with the same ambient Lie algebra. [Knapp–Vogan, Theorem 0.44](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf) [Januszewski, §1.4](https://arxiv.org/pdf/1604.04253)

**Lemma.** With the notation above, the map $\mathcal R(K)\otimes_{\mathbb C}X\to A\otimes_B X$ defined by $f\otimes x\mapsto[f\otimes x]$ is surjective and natural in $X$.

**Proof.** For $a\in A$ and $u\in U(\mathfrak g)$, choose a compact local identity of $B$ fixing $x$. Balancing first with the local identity and then with its product by $u$ gives $[(a\cdot u)\otimes x]=[a\otimes ux]$. The right ordering expresses every element of $A$ as a finite sum of elements $f\cdot u$ with $f\in\mathcal R(K)$, so the stated map is surjective. Naturality follows from the formula for the induced map on pure tensors. $\square$

**Lemma.** Let $V$ carry a representation $A$ of $U(\mathfrak g)$, and let $e\colon\mathcal R(K)\otimes V\to M$ be a linear map to a complex vector space. On right-ordered weak Hecke tensors, define the evaluation of $(1\otimes f)\cdot u$ at $v\in V$ to be $e(f\otimes A(u)v)$. If this evaluation vanishes on the defining compact differential relations for every $v$, it descends to the pair Hecke algebra.

**Proof.** The invertible right ordering defines the evaluation by linearity on the full weak Hecke space. Right multiplication by $w\in U(\mathfrak g)$ sends the enveloping factor $u$ to $uw$, so evaluation after this multiplication equals evaluation at $A(w)v$. Every element of the differential ideal is a linear combination of right enveloping multiples of the defining compact relations. The hypothesis therefore implies that the evaluation vanishes on the ideal for every coefficient $v$. $\square$

**Lemma.** Let $E(a,v)$ be a bilinear evaluation on $\mathcal R(\mathfrak g,K)\times X$. Suppose $E(a\cdot u,v)=E(a,A_X(u)v)$ for $u\in U(\mathfrak g)$. For $f\in\mathcal R(K)$ let $\theta(f)$ denote the class of $1\otimes f$. It suffices to verify
```math
E(\theta(f)\cdot r^*b,v)=E(\theta(f),B_X(b)v)
```
for $b\in\mathcal R(H)$ and $v\in X$. Under this hypothesis $E$ descends to Bernstein induction.

**Proof.** Fix $f$ and $v$. Compare the linear maps $t\mapsto E(\theta(f)\cdot t,v)$ and $t\mapsto E(\theta(f),t v)$ on the smaller pair Hecke algebra. On a right-ordered tensor $t=(1\otimes b)\cdot u$, the two action formulas and the hypothesis give equality by substituting $A_X(u)v$ for $v$. Such tensors span the smaller Hecke algebra, so the equality holds for every $t$. Apply it to the left-ordered tensor $t=u\otimes b$ and transfer $u$ to the coefficient on the right side. This gives compact balancing on $\theta(f)\cdot u$, and these elements span the larger Hecke algebra. For arbitrary $a$, compact balancing at $A_X(u)v$ gives $E(a\cdot t,v)=E(a,t v)$ on each right-ordered tensor $t$. Linearity then gives the defining Bernstein balance for all $t$. $\square$

**Lemma.** Let $\mathfrak h\subseteq\mathfrak g$ be a compact-group-equivariant Lie subalgebra containing the image of the compact tangent inclusion, and suppose that the actions defining the two smaller pairs are compatible with the same inclusions. Let $X$ be the coefficient module and $X_{\mathfrak h}$ its Lie restriction. Right-ordered evaluation into the Bernstein module for $(\mathfrak h,K)$ descends through the ambient Hecke differential ideal.

**Proof.** On the compact-Lie weak Hecke algebra, evaluate after applying the inclusion into the ambient weak Hecke algebra. For a right-ordered tensor $(1\otimes f)\cdot u$ with $u\in U(\mathfrak h)$, the result is the class of the compact tensor with coefficient $u x$, for $x\in X_{\mathfrak h}$. The class of $(1\otimes f)\cdot u$ tensored with $x$ in compact-Lie Bernstein induction gives the same class, by enveloping balancing. The two evaluations therefore agree by linearity. The inclusion sends each defining compact differential relation for $\mathfrak h$ to the defining ambient relation. Since the former has zero class in the compact-Lie Hecke algebra, the ambient evaluation vanishes on each defining relation. The descent criterion gives the assertion. $\square$

**Lemma.** Let $a\in\mathcal R(\mathfrak g,K)$, $b\in\mathcal R(H)$, and $x\in X$. In ordinary Bernstein induction,
```math
[(a\cdot r^*b)\otimes x]=[a\otimes B_X(b)x],
```
where $B_X(b)$ is the compact action on $X$.

**Proof.** Use the defining balanced tensor relation applied to the class of $1\otimes b$ in the smaller Hecke algebra. Its right action is convolution by $r^*b$, and its action on $X$ is $B_X(b)$. $\square$
