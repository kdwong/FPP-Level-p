# The first level for classical real groups

[Theorem 1.1](../AlgebraicFPP/ClassicalReferences.lean#L77) · [Corollary 10.2](../AlgebraicFPP/ClassicalReferences.lean#L88) · [Proofs by section](../AlgebraicFPP/Applications.lean) · [Manuscript](../../paper/FPP_Classical.pdf) · [Original verification record](ClassicalCases.json)

## The deduction under the three hypotheses of §7

[Theorem 1.1](../AlgebraicFPP/ClassicalReferences.lean#L77) and [Corollary 10.2](../AlgebraicFPP/ClassicalReferences.lean#L88) now use the [external results](../../docs/knowledge/paper/admissions.md) in the stated coordinates. Their [printed types](theorem-statements.txt#L358) retain the three hypotheses on the genuine series of §7. The [two special linear cases](../AlgebraicFPP/GeneralLinearFirstLevel.lean) do not use those hypotheses. See [the logical dependence of the principal results](../../docs/knowledge/paper/dependence.md).

The fourteen propositions below are the hypotheses of the earlier [reduction for simple groups](../AlgebraicFPP/Paper.lean#L49) and its [product corollary](../AlgebraicFPP/ClassicalCasesCorollary102.lean#L24). They describe intermediate steps in the proof.

## Definitions

Let $G$ be a connected affine algebraic group of finite type over $\mathbb R$ whose real Lie algebra $\mathfrak g_0$ is simple. Suppose that each simple ideal of $\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0$ has Dynkin type $A$, $B$, $C$ or $D$. Connectedness here means that the only idempotents in the [coordinate algebra](../ClassicalFPP/ClassicalGroup.lean) are $0$ and $1$. Let $K$ be a maximal compact subgroup of $G(\mathbb R)^\circ$ with the [prescribed inclusion and adjoint action](../AlgebraicFPP/CompactPair.lean). Write $\mathfrak g=\mathfrak k\oplus\mathfrak p$ for the complexified Cartan decomposition.

Fix compatible compact weight data $D$ with the Killing norm up to scale and a positive system for the complex Cartan subalgebra. Let $\Delta$ denote the set of simple roots. The [fundamental parallelepiped](../ClassicalFPP/RationalFirstLevel.lean) in the real dominant chamber is
```math
\mathcal P=\{\Lambda\mid 0\leq\langle\Lambda,\alpha^\vee\rangle\leq 1
          \text{ for every }\alpha\in\Delta\}.
```

Let $X$ be a simple Harish–Chandra module for the given pair. Denote its lowest $K$-types with respect to $D$ by $\mathcal L(X)$ and its full $\sigma$-isotypic space by $X[\sigma]$. Define the [first level](../AlgebraicFPP/HCFirstLevel.lean) by
```math
X_{\leq\mathfrak p}
=\sum_{\tau\in\mathcal L(X)}
\left(X[\tau]+\sum_{\substack{\sigma\in\widehat K\\
\mathrm{Hom}_K(\sigma,\tau\otimes\mathfrak p)\ne0}}X[\sigma]\right).
```

A [proper weakly good realization](../AlgebraicFPP/LeftRealization.lean) of $X$ consists of a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$ with the specified Levi pair, a simple Harish–Chandra module $Z$ for that pair with infinitesimal character $\xi$, and an isomorphism $X\simeq\mathcal L_S^{\mathfrak q}(Z)$ in the normalization of the paper. Here $\mathcal L_S^{\mathfrak q}$ denotes left derived induction in degree $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. The shifted pairings of $\xi+\rho(\mathfrak u)$ with all the coroots of $\mathfrak u$ must be nonnegative, where $\rho(\mathfrak u)$ is the half-sum of the roots in $\mathfrak u$.

## Hypotheses of the reduction

The [reduction to the classical cases](../AlgebraicFPP/Paper.lean) takes the following fourteen propositions as hypotheses. Each link gives the full statement, including the groups, parameters and quantifiers. The [comparison with the cited results](OriginalHypotheses.md) explains why the integral orthogonal case requires descent and why the real linear case requires a test of the reflection before the character comparison. The conditions on the projected orthogonal parameters and the ordinary intertwining operators remain hypotheses of the reduction.

| Case | Hypothesis |
| --- | --- |
| Real forms | [Classification of the real forms with simple classical complexification](../AlgebraicFPP/ClassicalMatrixRealForms.lean#L58) |
| Complex groups viewed as real | [First-level assertion for the given complex classical group](../AlgebraicFPP/ClassicalCases.lean#L27) |
| Cohomological induction | [Irreducibility in the strictly good range for left derived induction](../AlgebraicFPP/ClassicalLeftInduction.lean#L20) |
| Special unitary groups | [First-level assertion in the required scalar degrees](../AlgebraicFPP/UnitaryDegrees.lean#L28) |
| Split symplectic groups | [Nonzero scalar on the active lowest vectors for opposite relative inductions](../ClassicalFPP/SplitLowestScalar.lean#L87) |
| Split symplectic groups | [Existence of normalized values of the standard integrals](../ClassicalFPP/SplitKnappSteinValues.lean#L171) |
| Split symplectic groups | [Langlands image condition for the positive intertwiner on an irreducible summand](../ClassicalFPP/SplitPositiveImage.lean#L69) |
| Symplectic groups | [Classification statements for the original symplectic groups](../ClassicalFPP/ExternalSymplecticClassification.lean#L31) |
| Split symplectic groups | [Ordinary correspondence for the specified split and scalar discrete parameters](../ClassicalFPP/ExternalSymplecticParameters.lean#L196) |
| Quaternionic symplectic groups | [Normalized standard intertwining operators on the ordinary modules](../ClassicalFPP/SectionFiveQuaternionicKnappSteinInput.lean#L157) |
| Quaternionic symplectic groups | [Ordinary correspondence with trivial highest weight on the compact residual factor](../ClassicalFPP/ExternalQuaternionicParameters.lean#L73) |
| Real orthogonal groups and their compact covers | [Quotient by the full rotation, integral signs on the quotient and genuine images on the cover](../AlgebraicFPP/OrthogonalDescent.lean#L40) |
| Real linear case | [Character data for the orthogonal labels when the full module is Hermitian](../AlgebraicFPP/OrthogonalLabelCharacters.lean#L33) |
| Quaternionic linear case | [Angular characters of the inducing data](../AlgebraicFPP/QuaternionicAngularCharacter.lean#L27) |

## Theorem 1.1 under the stated hypotheses

**Theorem.** Assume the fourteen propositions above. Let $X$ carry a nondegenerate invariant Hermitian form $H$ and have dominant real infinitesimal character $\Lambda$. If $X$ has no proper weakly good realization and $\Lambda\notin\mathcal P$, then there exist $v,w\in X_{\leq\mathfrak p}$ such that
```math
H(v,v)>0\qquad\text{and}\qquad H(w,w)<0.
```

**Proof.** By the [equivalence of the two normalizations](../AlgebraicFPP/LeftMain.lean), it suffices to establish the first-level assertion in the right derived normalization. The [real-form reduction](../AlgebraicFPP/ClassicalCases.lean) treats the complex case by the second hypothesis and reduces the other cases to the matrix forms of the first hypothesis.

In the compact case one applies the [compact good-range result](../AlgebraicFPP/CompactGoodRange.lean). For the split and quaternionic symplectic cases apply the [split theorem](../AlgebraicFPP/SplitSymplecticTheorem.lean) and the [quaternionic theorem](../AlgebraicFPP/QuaternionicSymplecticTheorem.lean), respectively, with the ordinary correspondences and intertwining hypotheses above. In the real orthogonal case, [separate the two central characters](../AlgebraicFPP/OrthogonalDescent.lean). Apply §7 to genuine modules. By Lemma 10.1, nongenuine modules descend to the orthogonal quotient, where §6 applies. The [proof of this reduction](OrthogonalResidualImages.md#the-reduction-in-the-order-of-the-manuscript) explains why the distinction is necessary. For $\mathrm{SO}^*(2n)$ apply the [quaternionic orthogonal theorem](../AlgebraicFPP/StarOriginalTheorem.lean) with the good-range and unitary summand results.

The [special unitary case](../AlgebraicFPP/SpecialUnitaryLinearForm.lean) follows from the assertion in the prescribed scalar degrees. In the [real linear case](../AlgebraicFPP/RealOriginalTheorem.lean), apply the [reflection alternative](../AlgebraicFPP/RealFullHermitian.lean#L61). If the connected module already has both signs on the first level, the conclusion follows. Otherwise the full module carries a nondegenerate invariant Hermitian form, so the [spectral comparison](../AlgebraicFPP/RealSpectralTransfer.lean#L65) applies. In the [quaternionic linear case](../AlgebraicFPP/QuaternionicOriginalTheorem.lean) apply the quaternionic character hypothesis and good-range irreducibility. These cases exhaust the alternatives in the real-form reduction. The conclusion is precisely [indefiniteness on the first level](../ClassicalFPP/FirstLevel.lean). $\square$

## Corollary 10.2

**Corollary.** Let $G_1,\ldots,G_m$ be a nonempty finite list of [classical factors](../AlgebraicFPP/ClassicalProductFactor.lean). Assume the preceding hypotheses, with the complex first-level hypothesis required for each factor in the list. Let $K_1,\ldots,K_m$ be the compact groups of the factors, and equip the direct sum of their real Lie algebras with the product Cartan involution. Let $K'$ be a compact realization for this involution whose complexified coordinate algebra is of finite type. Suppose that a morphism
```math
\pi\colon K_1\times\cdots\times K_m\longrightarrow K'
```
is surjective on real points and preserves the prescribed adjoint action. More precisely, if $A$ and $B$ are the respective real coordinate algebras of $K'$ and of the product, then $\pi^*\colon A\to B$ is a morphism of Hopf algebras, and every real point $k\colon A\to\mathbb R$ has the form $t\circ\pi^*$ for some real point $t\colon B\to\mathbb R$. Under these [compatibility conditions](../AlgebraicFPP/ClassicalCasesCorollary102.lean), the first-level assertion holds for the resulting pair for all compact weight data of Killing norm and all positive Cartan data.

**Proof.** Apply the theorem to each factor. The [product and covering argument](../AlgebraicFPP/ClassicalCasesCorollary102.lean) then gives the asserted first-level conclusion. $\square$
