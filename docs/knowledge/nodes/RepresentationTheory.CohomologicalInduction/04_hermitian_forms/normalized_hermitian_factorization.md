---
id: classical_fpp.normalized_hermitian_factorization
title: The normalized parabolic comparison and the Levi Hermitian form
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_invariance_opposite_induction
- classical_fpp.opposite_pair_irreducibility
- classical_fpp.rational_hermitian_counit
- classical_fpp.rational_right_adjoints
- classical_fpp.determinant_hermitian_adjoint
- classical_fpp.right_cohomological_induction
- classical_fpp.hermitian_dual_complexes
- classical_fpp.hecke_regular_completion
- classical_fpp.compact_relative_degree
- classical_fpp.bernstein_zuckerman_compact_multiplicity
source:
  spans:
  - artifact: vogan-unitarizability-1984
    locator: Definition 6.9 and Proposition 6.10
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicCompactHermitian
  - ClassicalFPP.RightCohomologicalFunctor
  - ClassicalFPP.NormalizedOppositeHermitianFactorization
  - ClassicalFPP.NormalizedLeviHermitianDual
  - ClassicalFPP.NormalizedRightHermitianComparison
  - ClassicalFPP.NormalizedCohomologicalHermitianDual
  - ClassicalFPP.NormalizedOppositeComparisonIso
  - ClassicalFPP.GoodRangeCohomologicalHermitian
  - ClassicalFPP.CohomologicalBottomLayerSubmodule
  - ClassicalFPP.RelativePBWInductionEmbedding
  - ClassicalFPP.CompactOppositeParabolicPair
  - ClassicalFPP.CohomologicalBottomLayerMap
  - ClassicalFPP.BottomLayerMorphism
  - ClassicalFPP.HermitianFormRestriction
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.normalizedLeviInvariantHermitianForm
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedOppositeAlgebraicHermitian_with_counit
  - ClassicalFPP.ProperThetaStableParabolic.normalizedCoinduction_lift
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeHermitianMap_counit
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeToCoinduced
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeToCoinduced_injective
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedOppositeHermitianComparison
  - ClassicalFPP.ProperThetaStableParabolic.normalizedLeviHermitianDualIso
  - ClassicalFPP.ProperThetaStableParabolic.normalizedLeviHermitianDualIso_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeHermitianDual_normalizedCoinducedIso
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedRightHermitianComparison
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedRightHermitianComparison_in_degree
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedRightInducedPairing_factorization
  - ClassicalFPP.ProperThetaStableParabolic.exists_rightCohomologicalInductionHermitianDualIso_of_comparison
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeToCoinduced_isIso_of_finiteSupport
  - ClassicalFPP.ProperThetaStableParabolic.normalizedOppositeToCoinduced_isIso_of_finiteMultiplicity
  - ClassicalFPP.ProperThetaStableParabolic.exists_rightCohomologicalInductionHermitianSelfDual
  - ClassicalFPP.ProperThetaStableParabolic.exists_rightCohomologicalInductionHermitianSelfDual_of_isHarishChandra
  - ClassicalFPP.ProperThetaStableParabolic.exists_rightCohomologicalInductionHermitianForm_of_isIrreducible
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInducedCompactSubmodule
  - ClassicalFPP.exists_relativePBWInductionEmbedding
  - ClassicalFPP.ProperThetaStableParabolic.isCompl_compactRadical_oppositeParabolic
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeParabolicPair
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeParabolicPair_intoOpposite_adjoint
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeInducedCompactSubmodule_inductionEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeInducedPair
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactOppositeInducedPair_iso
  - ClassicalFPP.ProperThetaStableParabolic.rightCohomologicalInductionBottomLayerMap
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeHermitianForm_compactEnvelopingEvaluation
  - ClassicalFPP.ProperThetaStableParabolic.exists_oppositeHermitianForm_compactProjectionEvaluation
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInducedCompactHermitianForm
  - ClassicalFPP.ProperThetaStableParabolic.oppositeInducedCompactHermitianForm_toDualMorphism
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The normalized parabolic comparison and the Levi Hermitian form

**Theorem.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic, $\overline{\mathfrak q}$ its opposite, and $M\subset K$ the complexified compact Levi and maximal compact groups. Assume that complex points separate the coordinate algebras of $K$ and $M$. For an algebraic $(\mathfrak l,M)$-module $Z$, put $Z^\#=Z\otimes\det\mathfrak u$ and inflate it through the Levi projections. Write
```math
I=U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z^\#,\qquad
C=\mathrm{Coind}_{(\mathfrak q,M)}^{(\mathfrak g,M)}Z^\#,\qquad
W=U(\mathfrak k)\otimes_{U(\overline{\mathfrak q}\cap\mathfrak k)}Z^\# .
```
Let $F:I\to C$ be the canonical parabolic comparison to rational coinduction and $i:W\hookrightarrow I|_{\mathfrak k}$ the map $a\otimes z\mapsto a(1\otimes z)$. For $\mathfrak a=\mathfrak g,\mathfrak k$ let $\Gamma_{\mathfrak a,M}^K$ be the right adjoint of restriction from $(\mathfrak a,K)$ to $(\mathfrak a,M)$. Set $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$ and $X=R^S\Gamma_{\mathfrak g,M}^K(C)$. Under the restriction isomorphism for its target, the bottom-layer morphism is
```math
\beta_Z=R^S\Gamma_{\mathfrak k,M}^K(F|_{\mathfrak k}\circ i):
R^S\Gamma_{\mathfrak k,M}^K(W)\longrightarrow X|_{\mathfrak k}.
```

Suppose further that the adjoint action is defined over the given real form and that $\mathcal O(K)$ and $\mathcal O(M)$ are direct sums of finite-dimensional subcoalgebras with $\mathbb C\,1$ as a summand. Suppose $Z$ is irreducible of infinitesimal character $\lambda$ and carries a nondegenerate invariant Hermitian form. If
```math
\begin{aligned}
\dim_{\mathbb C}\,\mathrm{Hom}_M(T,Z)&<\infty&& (T\text{ finite-dimensional rational}),\\
\mathrm{Re}\,\langle\lambda+\rho(\mathfrak u),\alpha^\vee\rangle&\ge0&&(\alpha\in\Delta(\mathfrak u)),
\end{aligned}
```
where $\rho(\mathfrak u)$ is the half-sum of the nilradical roots, then
```math
F:I\xrightarrow{\ \sim\ }C\quad\text{in }(\mathfrak g,M),\qquad
X\cong X^h\quad\text{in }(\mathfrak g,K).
```
Here $X^h$ is the rational part of the conjugate dual of $X$.

**Proof.** Coinduction preserves the injectivity of the Levi form morphism by the counit characterization. Since $F$ is injective, its factorization gives a separating pairing on opposite induction. The conjugate opposite induced module has finite compact Levi multiplicities by the scalar grading and the preservation of multiplicities under twisting and conjugation. Its transposed compact local identities therefore have finite-dimensional images. The separating pairing is consequently surjective onto the rational Hermitian dual, which gives surjectivity of $F$. The same finite-multiplicity argument identifies $Z$ with $Z^h$. In degree $S$, the natural ambient Bernstein–Zuckerman comparison and the derived Hermitian duality identify the dual of $R^S\Gamma(C(Z))$ with $R^S\Gamma(C(Z^h))$. Applying induction to $Z\cong Z^h$ gives $X\cong X^h$. Relative PBW identifies $W$ with the compact enveloping span of the inducing vectors in $I$. Applying the compact derived functor to $F|_{\mathfrak k}\circ i$ gives the displayed morphism. $\square$

**Lemma.** Let $Z$ be an algebraic Levi pair module with invariant Hermitian form $b$. Write $V$ for its determinant twist, $I$ for normalized opposite induction, and $C$ for normalized rational coinduction. Let $j:V\to I$ be the inducing map, $q:I\to V$ the parabolic comparison counit, and $\epsilon:C\to V$ the coinduction counit. Pairing the normalized opposite form $H$ with the inducing vectors is given by
```math
H(jv,x)=b(v,q(x))
\qquad(v\in V,\ x\in I).
```
Here $Z$ and $V$ have the same underlying vector space. Under the coinduction adjunction on the rational Hermitian dual $I^h$, the form morphism $I\to I^h$ is the canonical comparison $I\to C$ followed by the coinduced Levi form morphism $C\to I^h$.

**Proof.** On a tensor $a\otimes w$ representing $a\,j(w)$, both sides of the first identity are computed by the relative Poincaré–Birkhoff–Witt projection of $a$ to the Levi enveloping algebra. This proves the equality on the balanced tensor product. The Hermitian dual counit $I^h\to V^h$ restricts a functional to the inducing vectors. Consequently the form morphism and the stated composite both have counit $I\xrightarrow{q}V\xrightarrow{b}V^h$, where the second arrow is the morphism defined by $b$. The coinduction adjunction gives equality of the morphisms. $\square$

The rational Hermitian dual of the determinant-twisted Levi module identifies with the determinant twist of the original rational Hermitian dual. This identification preserves evaluation on the underlying Levi vector spaces.

**Lemma.** In the notation of the preceding lemma, let $\Gamma$ denote the Zuckerman functor and $C(Z)$ the normalized coinduction of $Z$. There is an isomorphism $J:I^h\simeq C(Z^h)$ that identifies the coinduction counits under the isomorphism on the Levi coefficients. Write $F:I\to C(Z)$ for the canonical parabolic comparison, and write $H^\flat$ and $b^\flat$ for the morphisms defined by $H$ and $b$. For every $n\ge 0$,
```math
 R^n\Gamma(J)\circ R^n\Gamma(H^\flat)
 =
 R^n\Gamma\bigl(C(b^\flat)\bigr)\circ R^n\Gamma(F).
```

**Proof.** The coinduction adjunction gives $J$ from the evaluation-preserving isomorphism on the Levi coefficients. With respect to the common counit, the transported form morphism and $C(b^\flat)\circ F$ both give $b^\flat\circ q$. The adjunction and functoriality of $R^n\Gamma$ give the result. $\square$

**Lemma.** Write $B_n$ for the $n$th left derived Bernstein functor and $X=R^n\Gamma(C(Z))$. Assume that $R^n\Gamma(F)$ is an isomorphism and let $E:B_n\simeq R^n\Gamma$ be a natural isomorphism. Set $t=R^n\Gamma(F)\circ E_I$. For every isomorphism $d:(B_nI)^h\simeq R^n\Gamma(I^h)$, define the pairing morphism $p:X\to X^h$ and the isomorphism $e:X^h\simeq R^n\Gamma(C(Z^h))$ by
```math
p=(t^{-1})^h\circ d^{-1}\circ R^n\Gamma(H^\flat)\circ E_I\circ t^{-1},
\qquad e=R^n\Gamma(J)\circ d\circ t^h .
```
Then $e\circ p=R^n\Gamma(C(b^\flat))$.

**Proof.** In the composite $e\circ p$, cancel $t^h$ against $(t^{-1})^h$ and $d$ against $d^{-1}$. Apply the preceding lemma to $R^n\Gamma(J)\circ R^n\Gamma(H^\flat)$. The remaining product $R^n\Gamma(F)\circ E_I\circ t^{-1}$ is the identity on $X$. $\square$

**Lemma.** Let $W$ be the image of $U(\mathfrak k)\otimes V$ in $I$ under the map $a\otimes v\mapsto a j(v)$. The canonical map

```math
U(\mathfrak k)\otimes_{U(\overline{\mathfrak q}\cap\mathfrak k)}V \longrightarrow W
```

is an isomorphism for the compact Lie action and the rational compact Levi coaction. Here $\overline{\mathfrak q}$ is the opposite parabolic and its intersection with $\mathfrak k$ acts on $V$ through the opposite Levi projection. Applying middle-degree compact Zuckerman induction to $W\hookrightarrow I\xrightarrow{F}C$ gives the bottom-layer map to the restriction of normalized cohomological induction. If $a,c\in U(\mathfrak k)$ and $v,w\in V$, then $H(a j(v),c j(w))$ is obtained by evaluating the Levi form against the compact parabolic enveloping projection of $a^*c$.

**Proof.** The compact positive nilradical complements the compact opposite parabolic. Extend a basis of the compact positive nilradical to a basis of the ambient positive nilradical and order the enlarged basis compatibly. In the resulting relative Poincaré–Birkhoff–Witt coordinates, the canonical map extends the exponents by zero. It is therefore injective, and its image is $W$. The map intertwines the compact Lie action by the universal property of enveloping-algebra induction. The enveloping coactions commute with the compact inclusion, so the quotient coactions also commute with the canonical map. The comparison with restriction of the normalized derived functor gives the bottom-layer map. For the form, apply adjunction for $a$ and the formula for the parabolic counit. The ambient adjoint preserves the compact enveloping image, and the ambient projection restricts to the compact projection there. $\square$ [Vogan, Definition 6.9 and Proposition 6.10](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-unitarizability-annals-1984.pdf#page=35)

**Lemma.** Write $I_{\mathfrak k}$ for $I$ restricted to the compact Lie algebra, $i:W\to I_{\mathfrak k}$ for the inclusion, and $e:(I^h)|_{\mathfrak k}\to (I_{\mathfrak k})^h$ for the natural evaluation-preserving isomorphism. The morphism representing the restricted form on $W$ is
```math
i^h\circ e\circ (H^\flat)|_{\mathfrak k}\circ i.
```

**Proof.** Restriction to the compact Lie algebra retains both the pairing and the compact coaction. The comparison $e$ preserves evaluation on the underlying vector space. Precomposition in the rational Hermitian dual then evaluates the displayed composite at $w_1,w_2\in W$ as $H(iw_1,iw_2)$. Injectivity of evaluation gives the equality. $\square$

**Scope.** The usual Harish–Chandra admissibility hypothesis gives the finite compact multiplicities used in the proposition. If the induced module is irreducible, Hermitian transposition yields a nondegenerate invariant Hermitian form. The comparison on the selected constituent is proved in [Theorem 2.3](../../../paper/02.md#L35). Good-range irreducibility remains a separate hypothesis.
