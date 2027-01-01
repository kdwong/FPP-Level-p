---
id: classical_fpp.compact_regular_tensor
title: Tensor products and regular Hecke completion
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_density
- classical_fpp.compact_hecke_comodule
- classical_fpp.rational_point_separation
- classical_fpp.hecke_regular_completion
- classical_fpp.finite_pair_tensor_duality
- classical_fpp.completed_restriction
- classical_fpp.bernstein_restriction_action
- classical_fpp.lie_restriction_induction
source:
  spans:
  - artifact: proof-classicalfpp-completedrestrictiontensor
    locator: line 606, ClassicalFPP.PairHecke.completedRestrictionTensorInverse_density
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalRegularTensor
  - ClassicalFPP.CompactRegularDensity
  - ClassicalFPP.CompactRegularHom
  - ClassicalFPP.RegularHomTensor
  - ClassicalFPP.RegularCompletionTensor
  - ClassicalFPP.RegularHomTranslation
  - ClassicalFPP.RegularCompletionTranslation
  - ClassicalFPP.RegularCompletionEvaluation
  - ClassicalFPP.RegularCompletionAction
  - ClassicalFPP.RegularCompletionCompact
  - ClassicalFPP.BalancedTensorRegular
  - ClassicalFPP.RegularCompletionRestriction
  - ClassicalFPP.RegularCompletionAdjoint
  - ClassicalFPP.RegularCompletionAdjointComparison
  - ClassicalFPP.CompletedRestrictionTensor
  declarations:
  - ClassicalFPP.RationalComodule.regularTensorEquiv
  - ClassicalFPP.RationalComodule.regularTensorEquiv_colinear
  - ClassicalFPP.CompactHecke.regularDensityEquiv
  - ClassicalFPP.CompactHecke.regularDensityEquiv_colinear
  - ClassicalFPP.CompactHecke.compactRegularHomEquiv
  - ClassicalFPP.PairHecke.regularPairCompactComoduleHomEquiv
  - ClassicalFPP.RationalComodule.tensorHomEquiv
  - ClassicalFPP.RationalComodule.cofreeHomEquiv
  - ClassicalFPP.RationalComodule.regularHomTensorDualEquiv
  - ClassicalFPP.RationalComodule.regularTensorEquiv_matrixCoefficient
  - ClassicalFPP.RationalComodule.regularHomTensorDualEquiv_symm_tmul_eval
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv
  - ClassicalFPP.CompactHecke.regularDensityEquiv_rightPoint
  - ClassicalFPP.CompactHecke.regularDensityEquiv_rightConvolution
  - ClassicalFPP.RationalComodule.regularHomTensorDualEquiv_symm_atPoint
  - ClassicalFPP.PairHecke.regularCompletionCompactAction
  - ClassicalFPP.PairHecke.regularCompletionCoordinateHomEquiv_atPoint
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv_symm_atPoint
  - ClassicalFPP.RationalComodule.finiteDual_matrixCoefficient
  - ClassicalFPP.RationalComodule.finiteDual_tensorAction_eval
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv_symm_tmul_eval
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv_symm_regularMap_tmul
  - ClassicalFPP.PairHecke.regularCompletionEnvelopingAction
  - ClassicalFPP.PairHecke.regularCompletionEnvelopingAction_regularMap
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv_symm_finiteEvaluation
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv_symm_lie_tmul
  - ClassicalFPP.PairHecke.regularCompletionTensorDualEquiv_symm_lie
  - ClassicalFPP.CompactHecke.full_action_of_compact
  - ClassicalFPP.PairHecke.rightCompactQuotient_represented
  - ClassicalFPP.PairHecke.regularCompletion_point_intertwines_convolution
  - ClassicalFPP.BalancedTensor.exists_regularMap_eq_on_finset
  - ClassicalFPP.BalancedTensor.regularMap_finiteEvaluation_ext
  - ClassicalFPP.PairHecke.completedHomAction_apply
  - ClassicalFPP.PairHecke.completedHomAction_compact
  - ClassicalFPP.PairHecke.completedRestrictionInclusion
  - ClassicalFPP.PairHecke.completedRestrictionInclusion_injective
  - ClassicalFPP.PairHecke.completedRestrictionInclusion_hecke
  - ClassicalFPP.PairHecke.completedRestrictionInclusion_convolution
  - ClassicalFPP.PairHecke.completedRestrictionInclusion_lie
  - ClassicalFPP.PairHecke.regularCompletionAdjointTransposeFull
  - ClassicalFPP.PairHecke.regularCompletionAdjointTransposeFull_eval
  - ClassicalFPP.PairHecke.regularCompletionAdjointTransposeFull_eq_sum
  - ClassicalFPP.PairHecke.regularCompletionAdjointCurriedMap
  - ClassicalFPP.PairHecke.regularCompletionAdjointCurriedMap_regularMap
  - ClassicalFPP.PairHecke.regularCompletionAdjointComparison
  - ClassicalFPP.PairHecke.completedRestrictionTensorDualIso
  - ClassicalFPP.PairHecke.completedRestrictionTensorDualNatIso
  - ClassicalFPP.PairHecke.completedRestrictionTensorInverse_density
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tensor products and regular Hecke completion

**Statement.** Let $C$ be the complex coordinate Hopf algebra of an affine group whose complex points separate $C$. For a right $C$-comodule $V$, equip $V\otimes C$ with the diagonal coaction, with the comultiplication as the coaction on $C$. This comodule is isomorphic to the cofree comodule on the underlying vector space of $V$, namely $V\otimes C$ with coaction on its second factor alone.

Suppose further that $C$ has the finite-dimensional coalgebra decomposition used to define the compact Hecke algebra $R$ and that the decomposition contains the trivial summand. Write $\lambda$ for the normalized integral and $\mathscr S$ for the antipode. The map from $C$ to $R$ defined by
```math
a\longmapsto \bigl(b\longmapsto\lambda(\mathscr S(a)b)\bigr)
```
is a linear isomorphism and intertwines the comultiplication coaction with the left regular coaction on $R$.

**Proof.** For a point $p$ of the group, write $\rho_V(p)$ for the action on $V$. The tensor comparison sends the value $z(p)$ of a tensor $z$ to $\rho_V(p)z(p)$. Its inverse uses $\rho_V(p^{-1})$. Right translation of functions by $q$ sends evaluation at $p$ to evaluation at $pq$. The representation identity $\rho_V(pq)=\rho_V(p)\rho_V(q)$ proves that the maps intertwine the stated coactions. Separation of points gives the corresponding equalities of tensors. For the density identification, inversion preserves the normalized integral and reverses convolution. Apply these identities to the right convolution formula for densities to obtain the corresponding formula for left convolution after inversion. $\square$

**Proposition.** If $U$ is a finite-dimensional right $C$-comodule and $Y$ is any right $C$-comodule, there is a complex linear isomorphism
```math
\mathrm{Hom}_C(C,Y\otimes U^*)\cong
\mathrm{Hom}_C(C,Y)\otimes U^*.
```
Here $\mathrm{Hom}_C$ denotes maps of right $C$-comodules. If $\mathcal H$ is the Hecke algebra of an algebraic pair and $X$ is a module for that pair, define its full regular completion by
```math
\widehat X=\mathrm{Hom}_{\mathcal H}(\mathcal H,X).
```
For every finite-dimensional module $T$ for the same pair, the regular completion satisfies a complex linear isomorphism
```math
\widehat{X\otimes T^*}\cong\widehat X\otimes T^*.
```

**Proof.** The rational tensor–Hom adjunction identifies maps $C\to Y\otimes U^*$ with maps $C\otimes U\to Y$. Interchanging factors and applying the cofree tensor comparison identifies the latter with maps from the cofree comodule on $U$ to $Y$. Such maps are precisely complex linear families, parametrized by $U$, of equivariant maps $C\to Y$. Since $U$ is finite-dimensional, this family space is $\mathrm{Hom}_C(C,Y)\otimes U^*$. For the Hecke assertion, restriction from the regular pair Hecke module to its compact Hecke algebra is an isomorphism on equivariant Hom spaces. The recovered compact coaction identifies compact Hecke intertwiners with comodule maps. Precomposing with the density identification gives the stated coordinate-comodule description of the full regular completion, to which the first assertion applies. $\square$

The inverse of the first isomorphism has an explicit matrix-coefficient formula. For $F\in\mathrm{Hom}_C(C,Y)$, $\varphi\in U^*$, $a\in C$ and $u\in U$, it satisfies
```math
\langle\Psi(F\otimes\varphi)(a),u\rangle=F(a\,c_{\varphi,u}),
\qquad
c_{\varphi,u}=(\varphi\otimes\mathrm{id})\delta_U(u).
```
Here $\Psi$ denotes the inverse comparison, $\delta_U$ is the coaction, and $\langle y\otimes\psi,u\rangle=\psi(u)y$. Lean verifies this identity by contracting the cofree tensor comparison.
**Proposition.** Write $K(\mathbb C)=\mathrm{Hom}_{\mathbb C\text{-alg}}(C,\mathbb C)$. For $p\in K(\mathbb C)$, define left translation by $(L_pa)(q)=a(pq)$ and let $A_pF=F\circ L_p$ on the coordinate Hom spaces. The density identification $E(a)(b)=\lambda(\mathscr S(a)b)$ satisfies
```math
E(L_pa)=E(a)*\delta_p,
\qquad \delta_p(a)=a(p),
```
where $*$ denotes convolution. Thus $A_p$ corresponds on the full regular completion to precomposition with right convolution by $\delta_p$. The inverse tensor comparisons satisfy
```math
\Psi(A_pF\otimes p\varphi)=A_p\Psi(F\otimes\varphi),
\qquad
\widehat\Psi(A_pG\otimes p\varphi)=A_p\widehat\Psi(G\otimes\varphi),
```
for $F\in\mathrm{Hom}_C(C,Y)$, $G\in\widehat X$, and $\varphi$ in the corresponding finite-dimensional dual module. Here $\widehat\Psi$ is the inverse comparison for full regular completions, and $(p\varphi)(u)=\varphi(p^{-1}u)$ is the contragredient action.

**Proof.** The convolution identity for the normalized integral, together with the antipode identity, gives the displayed formula for $E$. Left and right translations commute, so precomposition with $L_p$ preserves comodule homomorphisms. The contragredient identity implies
```math
L_p(c_{p\varphi,u})=c_{\varphi,u}.
```
Apply the matrix-coefficient formula for $\Psi$ and the multiplicativity of $L_p$ to obtain the first equivariance identity. The coordinate description of the full regular completion intertwines $A_p$ with right convolution, so the first identity gives the second. $\square$

**Proposition.** For a rational comodule $Y$, a finite-dimensional rational comodule $U$, and $f\in\mathrm{Hom}_{\mathbb C}(C,\mathbb C)$, let $f$ act by contraction with the coaction. Write $f_b(c)=f(bc)$. For every $y\in Y$, $\varphi\in U^*$ and $u\in U$,
```math
\langle f\cdot(y\otimes\varphi),u\rangle
=f_{\mathscr S(c_{\varphi,u})}\cdot y.
```
Let $X$ and $T$ be modules for an algebraic pair with pair Hecke algebra $\mathcal H$, and suppose $T$ is finite-dimensional. Define the regular map by $\iota_X(x)(h)=hx$ for $x\in X$ and $h\in\mathcal H$. For every $x\in X$ and $\varphi\in T^*$, the inverse tensor comparison satisfies
```math
\widehat\Psi\bigl(\iota_X(x)\otimes\varphi\bigr)
=\iota_{X\otimes T^*}(x\otimes\varphi).
```
For every $F\in\widehat X$, $\varphi\in T^*$, $a\in C$ and $u\in T$, its evaluation on a compact density is
```math
\left\langle
  \widehat\Psi(F\otimes\varphi)\bigl(i(E(a))\bigr),u
\right\rangle
=F\bigl(i(E(a\,c_{\varphi,u}))\bigr),
```
where $i:R\to\mathcal H$ is the compact Hecke inclusion.

**Proof.** Let $\mathrm{ev}_u(\varphi)=\varphi(u)$. The matrix coefficient of the contragredient satisfies
```math
c^{U^*}_{\mathrm{ev}_u,\varphi}
=\mathscr S(c^U_{\varphi,u}).
```
Contracting the tensor coaction gives the first identity. For the density $E(a)$, multiplication of its argument by $\mathscr S(b)$ gives $E(ab)$, by the multiplicativity of the antipode. The coordinate description of regular completion and the preceding matrix-coefficient formula give the displayed evaluation identity. Applying the tensor-action identity to $f=E(a)$ shows that the two regular-module homomorphisms in the assertion for the regular maps agree on every compact density. Restriction to the compact Hecke algebra is injective, so the homomorphisms agree on all of $\mathcal H$. $\square$

**Proposition.** Let $x\in\mathfrak g$. Right enveloping multiplication defines an action $D_x$ on $\widehat X$. With the diagonal action on $\widehat X\otimes T^*$, the inverse tensor comparison satisfies
```math
\widehat\Psi(D_xF\otimes\varphi+F\otimes x\varphi)
=D_x\widehat\Psi(F\otimes\varphi).
```
This identity holds on every tensor, and the regular map intertwines the ordinary enveloping action with this completed action.

If $\mathfrak g$ is finite-dimensional, finite-dimensional tensor–Hom duality defines a unique complex linear map
```math
\beta_X:\widehat X\longrightarrow\widehat X\otimes\mathfrak g^*
```
such that $\langle\beta_X(F),x\rangle=D_xF$, where $\langle F\otimes\varphi,x\rangle=\varphi(x)F$. For every finite basis $(x_j)$ of $\mathfrak g$ and its dual basis $(x_j^*)$,
```math
\beta_X(F)=\sum_j D_{x_j}F\otimes x_j^*.
```

**Proof.** For any fixed Hecke element, evaluation of $\widehat\Psi(F\otimes\varphi)$ depends on finitely many values of $F$: choose a right compact local identity and a basis of $T$, and use the preceding density evaluation formula. Every regular-module homomorphism agrees on any prescribed finite set with the regular map of a single vector. Apply this finite agreement to both sides of the asserted identity. On ordinary vectors the identity follows from the right-multiplier formula and the diagonal tensor action. Linearity extends the identity from elementary tensors to all tensors. Finite-dimensional tensor–Hom duality defines $\beta_X$, and evaluation on the basis vectors proves its finite-sum formula. $\square$

**Proposition.** Let $B$ be a complex coordinate Hopf algebra whose algebraic points separate $B$, let $r:C\to B$ be a coalgebra homomorphism, and let $V$ be a rational right $B$-comodule. If a complex linear map $L:V\to\widehat X$ intertwines the actions of all algebraic points with the pulled-back compact actions on $\widehat X$, then $L$ intertwines every convolution functional in $B^*=\mathrm{Hom}_{\mathbb C}(B,\mathbb C)$.

**Proof.** For every fixed $h\in\mathcal H$, there exists $z_h\in\mathcal H\otimes C$ such that right compact multiplication satisfies
```math
R_f(h)=(\mathrm{id}\otimes f)(z_h)\qquad(f\in C^*).
```
Indeed, the density identification satisfies
```math
E\bigl((f\otimes\mathrm{id})\Delta(a)\bigr)=E(a)*f,
```
and the assertion follows on ordered Hecke tensors and hence on their quotient. Write $\ell_h(v)=L(v)(h)$. The assumed point identities imply
```math
(\ell_h\otimes\mathrm{id})\delta_V(v)
=(L(v)\otimes r)(z_h),
```
because algebraic points separate the tensors. Contracting this equality with an arbitrary element of $B^*$ gives the conclusion. In addition, an intertwiner from a rational comodule for the compact Hecke action intertwines the full convolution action whenever the target action extends to the full dual: choose a compact local identity fixing the source vector and apply the compact intertwining identity to its product with the given functional. $\square$

**Proposition.** Let $(\mathfrak g,M)\to(\mathfrak g,K)$ be a restriction of algebraic pairs, with coordinate map $r:C\to B$ and the finite-dimensional coalgebra decompositions used to form both Hecke algebras. Define $J(X)\subseteq\widehat X$ to be the completed restriction, consisting of the vectors fixed by all sufficiently large local identities of the smaller compact Hecke algebra. Let $j:J(X)\hookrightarrow\widehat X$ be the inclusion. For $f\in B^*$, set $r^*f=f\circ r$. For $\gamma\in C^*$, write $A_\gamma F=F\circ R_\gamma$, with $R_\gamma$ the right compact multiplier. The reconstructed algebraic pair actions satisfy
```math
j(xv)=D_xj(v),\qquad
j(fv)=A_{r^*f}j(v)
\quad(x\in\mathfrak g,\ f\in B^*,\ v\in J(X)).
```

**Proof.** Inclusion intertwines the smaller Hecke action with precomposition by its right multipliers. On a compact generator, this right action is the pulled-back compact convolution action, since the enveloping factor is the identity. The preceding extension result gives compatibility for every smaller convolution functional. To compute the Lie action on a given local vector, choose a compact local identity fixing that vector. The pure Hecke tensor formed from this local identity and the enveloping generator computes the recovered Lie action. Its right multiplier is right enveloping multiplication followed by the compact multiplier fixing the vector. This proves the first identity. $\square$

**Proposition.** Let $\mu_X:X\to X\otimes\mathfrak g^*$ be the transpose of the ordinary Lie algebra action, so that evaluation at $x\in\mathfrak g$ sends $\mu_X(v)$ to $xv$. Postcomposition defines $\widehat\mu_X(F)=\mu_X\circ F$. The full tensor comparison satisfies
```math
\widehat\Psi\bigl(\beta_X(F)\bigr)=\widehat\mu_X(F).
```

**Proof.** Expand $\beta_X$ in a finite basis. On regular maps the equality is the transpose of the ordinary Lie action. Evaluation of each summand after $\widehat\Psi$ depends on finitely many evaluations of $F$, and postcomposition at a fixed Hecke element depends only on the value of $F$ at that element. Choose a single regular map agreeing with $F$ on the union of these finite sets and apply the equality for that regular map. $\square$

**Scope.** The full comparison, the natural tensor isomorphism on the local parts, the Lie and compact action identities, and the inclusion identities for completed restriction are proved. Compatibility with transposed adjoint evaluation gives the action identity for derived Bernstein induction. The resulting ambient middle-degree isomorphism follows from the Bernstein and Zuckerman action formulas. [Middle-degree comparison](../01_adjunctions/bernstein_zuckerman_compact_multiplicity.md)
