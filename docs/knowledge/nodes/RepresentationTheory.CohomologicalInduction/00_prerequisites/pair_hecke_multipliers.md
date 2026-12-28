---
id: classical_fpp.pair_hecke_multipliers
title: Right multiplication on the Hecke algebra of a pair
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_algebra
- classical_fpp.weak_pair_hecke_algebra
- classical_fpp.pair_hecke_algebra
- classical_fpp.compact_tangent_conjugation
source:
  spans:
  - artifact: proof-classicalfpp-heckelieinclusion
    locator: line 170, ClassicalFPP.PairHecke.lieInclusion_rightCompactQuotient
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HeckeRightOperators
  - ClassicalFPP.PairHeckeMultipliers
  - ClassicalFPP.FullHecke
  - ClassicalFPP.HeckeTensorOrder
  - ClassicalFPP.HeckeDifferentialDefect
  - ClassicalFPP.WeakHeckeCoaction
  - ClassicalFPP.HeckeDifferentialIdeal
  - ClassicalFPP.HeckeLieInclusion
  declarations:
  - ClassicalFPP.HeckeOperators.tensorOperator_apply_right
  - ClassicalFPP.HeckeOperators.rightEnveloping_mul
  - ClassicalFPP.PairHecke.rightCompact_eq_mul
  - ClassicalFPP.PairHecke.rightEnveloping_eq_mul
  - ClassicalFPP.PairHecke.rightCompactQuotient
  - ClassicalFPP.PairHecke.rightEnvelopingQuotient
  - ClassicalFPP.PairHecke.rightCompactQuotient_left
  - ClassicalFPP.PairHecke.rightEnvelopingQuotient_left
  - ClassicalFPP.PairHecke.rightCompactQuotient_mul
  - ClassicalFPP.PairHecke.rightCompactQuotient_pullback_mul
  - ClassicalFPP.PairHecke.rightEnvelopingQuotient_mul
  - ClassicalFPP.FullHecke.coefficient_pullback
  - ClassicalFPP.PairHecke.rightChangeOrderTensor
  - ClassicalFPP.PairHecke.rightQuotient_change_order
  - ClassicalFPP.PairHecke.rightCompactQuotientLinear
  - ClassicalFPP.PairHecke.rightEnvelopingQuotientLinear
  - ClassicalFPP.PairHecke.rightCompactQuotient_differential
  - ClassicalFPP.PairHecke.rightCompactQuotient_differential_pullback
  - ClassicalFPP.HeckeOperators.tensorOrderEquiv
  - ClassicalFPP.HeckeOperators.tensorOrderEquiv_symm_tmul
  - ClassicalFPP.PairHecke.rightTensorEquiv
  - ClassicalFPP.PairHecke.rightTensorEquiv_tmul
  - ClassicalFPP.PairHecke.rightEnveloping_rightTensorEquiv
  - ClassicalFPP.PairHecke.quotient_rightTensorEquiv
  - ClassicalFPP.PairHecke.rightTensorQuotient_tmul
  - ClassicalFPP.PairHecke.rightTensorQuotient_surjective
  - ClassicalFPP.FullHecke.product_left_enveloping_tmul
  - ClassicalFPP.FullHecke.differentialDefect_commutes_enveloping
  - ClassicalFPP.FullHecke.differentialDefect_covariant_atPoint
  - ClassicalFPP.FullHecke.differentialDefect_covariant_atPoint_of_inclusion
  - ClassicalFPP.PairHecke.weakTensorInFull_mul
  - ClassicalFPP.PairHecke.weakTensorInFull_atPoint
  - ClassicalFPP.PairHecke.weakTensor_leftConvolution
  - ClassicalFPP.PairHecke.differentialRightMultiples
  - ClassicalFPP.PairHecke.differentialIdeal_mem_iff_mem_rightMultiples
  - ClassicalFPP.PairHecke.differentialEnvelopingMultiples
  - ClassicalFPP.PairHecke.differentialIdeal_mem_iff_mem_envelopingMultiples
  - ClassicalFPP.PairHecke.weakLieInclusion
  - ClassicalFPP.PairHecke.weakLieInclusion_rightEnveloping
  - ClassicalFPP.PairHecke.weakLieInclusion_rightTensorEquiv_tmul
  - ClassicalFPP.PairHecke.weakLieInclusion_rightCompact
  - ClassicalFPP.PairHecke.weakLieInclusion_differentialRelation
  - ClassicalFPP.PairHecke.lieInclusion
  - ClassicalFPP.PairHecke.lieInclusion_tensorQuotient_tmul
  - ClassicalFPP.PairHecke.lieInclusion_compactTensorQuotient
  - ClassicalFPP.PairHecke.lieInclusion_rightEnvelopingQuotient
  - ClassicalFPP.PairHecke.lieInclusion_rightCompactQuotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Right multiplication on the Hecke algebra of a pair

**Statement.** Let $(\mathfrak g,K)$ be an algebraic pair satisfying the hypotheses of the ordered Hecke construction. Write $C$ for the compact coordinate Hopf algebra, $\mathcal R(K)$ for its compact convolution algebra, and $\mathcal R(\mathfrak g,K)$ for the quotient imposing the two compact infinitesimal actions. For $\eta\in C^*$ and $v\in U(\mathfrak g)$, the right operators on ordered tensors are
$$
(u\otimes f)\cdot\eta=u\otimes(f*\eta),
\qquad
(u\otimes f)\cdot v=\sum_i uv_i\otimes a_i f,
\quad \delta(v)=\sum_i v_i\otimes a_i.
$$
Here $(a_i f)(b)=f(a_i b)$ and $\delta$ is the adjoint coaction. Both operators descend to $\mathcal R(\mathfrak g,K)$, are linear in their parameters, commute with its left multiplication, and satisfy the composition laws for right actions. For $Y\in\operatorname{Lie}(K)$, the right operators satisfy $(x\cdot\iota(Y))\cdot f=x\cdot(\tau_Y*f)$ for all $x$ and $f\in C^*$, where $\tau_Y$ is the tangent functional at the identity and $\iota$ is the inclusion into $U(\mathfrak g)$. On the differential quotient the mixed identity is $(x\cdot f)\cdot v=\sum_i (x\cdot v_i)\cdot(a_i f)$. For a bialgebra homomorphism $r\colon C\to C'$, the pullback $r^*f=f\circ r$ commutes with coefficient multiplication in the sense that $a(r^*f)=r^*((r(a))f)$. The differential identity is compatible with pullback when the tangent functionals agree under $r^*$.

**Proof plan.**

1. Let $e$ range over the compact local identities indexed by finite sets of coalgebra summands. On an ordered tensor $z$, right convolution by $\eta$ is eventually multiplication by $1\otimes(e*\eta)$, since $z\cdot e=z$ and convolution is associative. Multiplication by $v\otimes e$ is right enveloping multiplication by $v$ followed by right convolution by $e$. Choosing $e$ large enough to fix the result of the enveloping multiplication gives eventual equality.
2. For each element of the differential ideal, either operator is therefore right multiplication by an element of the ordered Hecke algebra. It preserves the ideal and acts on the quotient. A common finite set gives right multiplication by the same element on $y$ and $xy$, which implies commutation with left multiplication by $x$.
3. Associativity of convolution gives the compact composition law, and multiplicativity of the adjoint coaction gives the enveloping composition law. For the differential identity, choose one local idempotent $e$ for all the operators in the equation. In the quotient, the class of $\iota(Y)\otimes(e*f)$ equals the class of $1\otimes(\tau_Y*e*f)$. Centrality of $e$ in the full convolution algebra identifies the latter with $1\otimes(e*\tau_Y*f)$, as required.
4. The inclusion of compact functionals into the full convolution dual induces an injective map of ordered tensor spaces and intertwines each right operator. Associativity of the full ordered multiplication proves the mixed identity on compact tensors. The two operators intertwine the surjective projection from tensors to the quotient, so the mixed identity descends. The pullback assertions follow from multiplicativity of the coordinate homomorphism and compatibility of the tangent functionals. $\square$

**Scope.** To obtain the right action of the Hecke algebra of the smaller pair, the operators must be combined using the adjoint coaction of the smaller pair and its compact differential relations. [Januszewski, §1.4](https://arxiv.org/pdf/1604.04253)

**Lemma.** If $\delta(u)=\sum_i u_i\otimes a_i$, the change from right enveloping multiplication on compact generators to the ordered tensor coordinates is the invertible linear map
$$
u\otimes f\longmapsto\sum_i u_i\otimes a_i f.
$$
Its inverse replaces each $a_i$ by its antipode. In particular, the images of compact tensors under right enveloping multiplication span the differential quotient.

**Proof.** Two successive changes of order give the iterated coaction, by the identity $(ab)f=a(bf)$. Inserting the antipode in one of the two coefficient factors reduces the product of those factors to the counit. The two Hopf identities give the inverse in both orders. The formula for right enveloping multiplication identifies the resulting map with the right ordering, which remains surjective after projection to the quotient. The right-ordering equivalence takes $u\otimes f$ to the weak tensor $(1\otimes f)\cdot u$. In these coordinates right multiplication by $v\in U(\mathfrak g)$ sends $u\otimes f$ to $uv\otimes f$. This follows from the composition law for right enveloping operators. $\square$

**Lemma.** Suppose the adjoint coaction differentiates to the adjoint Lie action. In the full convolution dual realization, the operator $\iota(Y)\otimes1-1\otimes\tau_Y$ commutes with every $u\otimes1$ for $u\in U(\mathfrak g)$.

**Proof.** The tangent product rule gives $a\tau_Y=\tau_Y(a)1+\varepsilon(a)\tau_Y$, where $1$ in the convolution algebra is the counit $\varepsilon$. The ordered multiplication then gives
$$
(1\otimes\tau_Y)(u\otimes1)
  =[\iota(Y),u]\otimes1+u\otimes\tau_Y.
$$
Subtract this identity from $(\iota(Y)\otimes1)(u\otimes1)=\iota(Y)u\otimes1$. $\square$

**Lemma.** Under the same hypotheses, suppose $\mathfrak g$ is finite-dimensional and has zero centre. For a complex point $p$ of $K$, let $e_p=1\otimes p$ denote its evaluation functional in the full realization, and write $D_Y=\iota(Y)\otimes1-1\otimes\tau_Y$. Then $e_pD_Y=D_{\operatorname{Ad}(p)Y}e_p$, where $\operatorname{Ad}(p)Y$ is the algebraic conjugate tangent vector.

**Proof.** Since $a p=p(a)p$ as functionals, the ordered product by $e_p$ on the left applies the evaluated adjoint coaction to the enveloping factor. The identity for the included tangent map sends $\iota(Y)$ to $\iota(\operatorname{Ad}(p)Y)$. For the compact factor, conjugating $\tau_Y$ gives $p*\tau_Y*p^{-1}=\tau_{\operatorname{Ad}(p)Y}$. Subtract the two identities. $\square$

**Lemma.** On the weak tensor space $U(\mathfrak g)\otimes\mathcal R(K)$, equip the first factor with the adjoint coaction and the second with the coaction of the left regular compact module. Left multiplication by $1\otimes f$ for $f\in\mathcal R(K)$ is contraction of the tensor coaction by $f$. The inclusion into the full convolution tensor space preserves multiplication and intertwines each algebraic point action with left multiplication by its evaluation functional.

**Proof.** On ordered pure tensors both products are computed by the same coefficient multiplication, since $(af)(b)=f(ab)$ also holds in the full dual. For the action at a point use $p(ab)=p(a)p(b)$ and the regular action of $p$ by left convolution. For $f\in\mathcal R(K)$, contraction of the tensor coaction on $u\otimes k$ uses the coefficient multiple $a_i f$ on the regular factor for each term $u_i\otimes a_i$ of the adjoint coaction of $u$. The resulting sum is $\sum_i u_i\otimes(a_i f)*k$, which is the ordered left multiplication formula. $\square$

**Lemma.** Suppose that complex points separate $C$, the adjoint coaction differentiates to the adjoint Lie action, and the tangent inclusion respects point conjugation. Then the two-sided ideal generated by the compact differential relations is the complex linear span of their right multiples in the weak Hecke algebra.

**Proof.** Embed the weak Hecke algebra in the full convolution tensor space. Let $S$ be the linear span of the elements $D_Y a$, where $a$ belongs to the embedded weak Hecke algebra and $D_Y$ is the difference defined above. Associativity gives right stability. Commutation of $D_Y$ with the enveloping algebra gives stability under left multiplication by $u\otimes1$. Point covariance makes the preimage of $S$ in the weak tensor space stable under every algebraic point. Separation by points makes this preimage a subcomodule. Since compact left multiplication is contraction of its coaction, the preimage is stable under left compact multiplication as well. The two left stability statements give left stability under every ordered tensor. Consequently the preimage is a two-sided ideal containing the original differential relations $D_Y(1\otimes f)$.

For each $a$ choose a compact left identity $1\otimes e$ on $a$. Then $D_Y a=(D_Y(1\otimes e))a$ by associativity. Thus $S$ is the image of the span of the right multiples of the original relations. Injectivity of the embedding gives the assertion. $\square$

**Corollary.** Under the same hypotheses, the compact differential ideal is spanned over $\mathbb C$ by the elements
$$
\bigl(D_Y(1\otimes f)\bigr)(u\otimes 1),
\qquad Y\in\operatorname{Lie}(K),\ f\in\mathcal R(K),\ u\in U(\mathfrak g).
$$
Here right multiplication by $u\otimes1$ is taken in the full convolution realization and preserves the embedded weak Hecke algebra.

**Proof.** By the preceding lemma, the image of the ideal in the full convolution space is spanned by the elements $D_Ya$ for weak Hecke tensors $a$. The invertible change of order expresses every such $a$ as a finite sum of products $(1\otimes f)(u\otimes1)$. Associativity gives the claimed spanning family. Conversely, every displayed generator has the form $D_Ya$ for an embedded weak Hecke tensor $a$. $\square$

**Lemma.** Let $j\colon\mathfrak h\to\mathfrak g$ be a $K$-equivariant Lie algebra homomorphism between two algebraic pairs with the same compact group. Suppose $j$ intertwines the compact tangent inclusions. Then $U(j)\otimes\mathrm{id}$ induces a homomorphism $\mathcal R(\mathfrak h,K)\to\mathcal R(\mathfrak g,K)$.

**Proof.** Naturality of the enveloping coaction shows that $U(j)\otimes\mathrm{id}$ respects ordered weak Hecke multiplication. Indeed, the coefficient factors in the product formula agree and $U(j)$ preserves multiplication of the enveloping factors. Tangent compatibility sends the weak differential relation in $\mathfrak h$ to the corresponding relation in $\mathfrak g$. Thus the map descends to the quotients. The weak map intertwines the right compact operators and the right enveloping operators for $U(j)$. For each vector choose a common sufficiently large compact local identity and use the descriptions of these operators as right products. In particular, the map preserves right-ordered pure tensors, and the induced map on quotients intertwines the two right multiplication operations. $\square$
