---
id: classical_fpp.parabolic_deformation_direction
title: A grading direction from the weakly good range into the good range
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.weak_range_core
- classical_fpp.weakly_good_def
- classical_fpp.parabolic_determinant_normalization
- classical_fpp.determinant_hermitian_adjoint
- classical_fpp.rational_determinant_twist
- classical_fpp.forms
source:
  spans:
  - artifact: proof-classicalfpp-determinanttwistinfinitesimalcharacter
    locator: line 194, ClassicalFPP.ProperThetaStableParabolic.determinantPowerLevi_hasLeviInfinitesimalCharacter
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicDeformationDirection
  - ClassicalFPP.ParabolicRhoDeformation
  - ClassicalFPP.ParabolicRadicalOrbit
  - ClassicalFPP.ParabolicCentralWordSeparation
  - ClassicalFPP.ParabolicRhoTrace
  - ClassicalFPP.PolynomialCharacterTwist
  - ClassicalFPP.ParabolicPolynomialHermitianFamily
  - ClassicalFPP.ParabolicPolynomialGram
  - ClassicalFPP.DeterminantUnitaryTwist
  - ClassicalFPP.EnvelopingCharacterTranslation
  - ClassicalFPP.DeterminantTwistInfinitesimalCharacter
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.deformationDirection
  - ClassicalFPP.ProperThetaStableParabolic.deformationDirection_coroot
  - ClassicalFPP.ProperThetaStableParabolic.deformationDirection_levi
  - ClassicalFPP.ProperThetaStableParabolic.deformationDirection_radical
  - ClassicalFPP.ProperThetaStableParabolic.goodRange_add_deformation
  - ClassicalFPP.ProperThetaStableParabolic.leviDeformationCharacter
  - ClassicalFPP.ProperThetaStableParabolic.leviDeformationCharacter_restrict
  - ClassicalFPP.ProperThetaStableParabolic.rhoU_radical_coroot_pos
  - ClassicalFPP.ProperThetaStableParabolic.rhoU_levi_coroot_real_zero
  - ClassicalFPP.ProperThetaStableParabolic.goodRange_add_rhoU
  - ClassicalFPP.ProperThetaStableParabolic.radicalRootSum_not_weylConjugate
  - ClassicalFPP.ProperThetaStableParabolic.radicalRootSum_not_weylConjugate_rhoRay
  - ClassicalFPP.ProperThetaStableParabolic.centralCharacter_add_radicalRootSum_ne
  - ClassicalFPP.ProperThetaStableParabolic.exists_centralElement_distinguishes_radicalWordWeights
  - ClassicalFPP.ProperThetaStableParabolic.leviRhoUCharacter_restrict
  - ClassicalFPP.envelopingCharacterTwist_polynomial
  - ClassicalFPP.ProperThetaStableParabolic.normalizedRhoTwist_action
  - ClassicalFPP.ProperThetaStableParabolic.exists_polynomialOppositeHermitianFamily
  - ClassicalFPP.ProperThetaStableParabolic.exists_polynomialOppositeGramFamily
  - ClassicalFPP.ProperThetaStableParabolic.determinantCharacter_conjugate_mul
  - ClassicalFPP.ProperThetaStableParabolic.determinantPowerLevi
  - ClassicalFPP.ProperThetaStableParabolic.determinantPowerLevi_action
  - ClassicalFPP.ProperThetaStableParabolic.determinantPowerLeviInvariantHermitianForm
  - ClassicalFPP.ProperThetaStableParabolic.determinantPowerLevi_isUnitarizable
  - ClassicalFPP.ProperThetaStableParabolic.determinantPowerLevi_hasLeviInfinitesimalCharacter
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A grading direction from the weakly good range into the good range

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic with grading element $T$ in its Cartan subalgebra. Let $B$ denote the Killing form of $\mathfrak g$. The functional $\nu=B(T,-)$ on the Cartan vanishes on Levi coroots and is real and strictly positive on nilradical coroots. For every weakly good parameter $\lambda$ and every real $t>0$, $\lambda+t\nu$ is good. The functional on the Cartan is the restriction of a Lie algebra character of $\mathfrak l$. The nilradical half-sum $\rho(\mathfrak u)$ has zero real evaluation on Levi coroots and strictly positive real evaluation on nilradical coroots. Consequently $\lambda+t\rho(\mathfrak u)$ is good for every weakly good $\lambda$ and every $t>0$. The character $\frac12\operatorname{tr}_{\mathfrak u}(\operatorname{ad}X)$ of $\mathfrak l$ restricts to $\rho(\mathfrak u)$. For any complex Lie algebra representation $\sigma$ on a vector space $V$ and scalar character $\chi$, the real parts of the matrix coefficients of the enveloping action of $\sigma+t\chi\,\mathrm{id}_V$ are polynomial in real $t$. Suppose the Levi representation carries an invariant Hermitian form. The normalized opposite enveloping modules along the half-trace deformation then carry invariant Hermitian forms $H_t$. For the inducing maps $j_t$, fixed enveloping elements $u_1,u_2$, and fixed inducing vectors $v,w$, the value $\operatorname{Re}H_t(u_1j_t(v),u_2j_t(w))$ is a real polynomial in $t$. For each finite list of such enveloping expressions, their Gram matrix has entries in $\mathbb R[T]$ and evaluates to the real part of the pairing on real linear combinations of the listed vectors. For every weakly good $\lambda$ and every $t\ge 0$, the Weyl orbit of $\lambda+(t+1)\rho(\mathfrak u)$ excludes every weight obtained from that weight by adding a nonzero sum of nilradical roots with nonnegative integral coefficients. The two weights therefore determine distinct Harish–Chandra central characters. For any finite family of such shifts there is a single ambient central element on which all the shifted characters differ from the unshifted character.

For every nonnegative integer $n$, the twist of the Levi module by $\det(\mathfrak u)^n$ realizes the half-trace deformation at $t=2n$ as an algebraic pair module. The same form on the inducing vector space remains invariant for the twisted module. Each such twist preserves unitarizability and sends a Levi infinitesimal character with parameter $\lambda$ to one with parameter $\lambda+2n\rho(\mathfrak u)$.

**Proof plan.**

1. For each root $\beta$, invariance of the canonical form on the coroot space gives $B(T,\beta^\vee)=\tfrac12 B(\beta^\vee,\beta^\vee)\beta(T)$. The squared length is the sum of the squares of the integral root evaluations on $\beta^\vee$. It is strictly positive since the term for $\beta$ is $4$.
2. The grading evaluates to zero on Levi roots and strictly positively on nilradical roots. Adding $t\nu$ increases each shifted radical evaluation strictly. The grading centralizes $\mathfrak l$ by the Cartan and root-space decomposition. Invariance of the Killing form gives $B(T,[X,Y])=B([T,X],Y)=0$ for $X,Y\in\mathfrak l$.
3. Pair each root $\alpha$ with its reflection $s_\beta\alpha$ in a root $\beta$. Their evaluations on $\beta^\vee$ are opposite. If $\beta(T)=0$, the reflection preserves the grading and hence the sum over the positive grading is zero. If $\beta(T)>0$, every pair that crosses from positive to nonpositive grading contributes positively because $\alpha(T)-(s_\beta\alpha)(T)=\alpha(\beta^\vee)\beta(T)$. Pairs wholly in the positive grading cancel, and the pair containing $\beta$ contributes strictly positively.
4. The nilradical is the direct sum of its one-dimensional root spaces. A Cartan element acts on each root space by its root evaluation, so the trace is the sum of the radical root evaluations. On the entire Levi the trace vanishes on brackets.
5. For a representation $\sigma$ and a scalar character $\chi$, send $x$ to $\sigma(x)+T\chi(x)\,\mathrm{id}_V$ in $\operatorname{End}_{\mathbb C}(V)[T]$. The second term is central and the character vanishes on brackets. The resulting Lie homomorphism extends to the enveloping algebra and its evaluation at $t$ is the twisted enveloping action. Applying a linear functional to its action on a vector and taking real parts coefficient by coefficient gives the asserted real polynomial.
6. The half-trace of the nilradical action transforms under the Levi conjugation by negative complex conjugation. A real multiple of this character preserves adjointness of the Levi form. After the determinant twist, apply the opposite enveloping pairing with its projection to the Levi enveloping algebra. Invariance moves $u_1$ to the second argument via its adjoint, so the pairing on the displayed generators is the real part of a single coefficient of the deformed Levi enveloping action.
7. Sum the squared absolute values of all coroot evaluations to obtain a Weyl-invariant positive definite squared norm on the Cartan dual. If $\zeta$ is the shifted weight and $\mu$ the stated root sum, the difference between the squared norms of $\zeta+\mu$ and $\zeta$ is the squared norm of $\mu$ plus twice the real part of the cross term. Each root contribution to the latter is nonnegative because it is a positive multiple of the real coroot evaluation of $\zeta$. The root sum is nonzero because its real grading evaluation is positive. The squared norm therefore increases strictly. The Harish–Chandra parametrization identifies equality of central characters with Weyl conjugacy.
8. The differential of the $n$-th determinant power is $n$ times the trace of the nilradical action, by the product rule at the identity. This is the half-trace deformation at $t=2n$. Let $p$ be a complex point of the compact Levi and $\bar p$ its conjugate. The actions of $\bar p$ and $p$ in the first and second arguments preserve the pairing $(x,y)\mapsto B(\bar x,y)$ on $\mathfrak u$, by invariance of the Killing form and compatibility of conjugation with the group action. The determinants therefore satisfy $\overline{\det(\bar p|_{\mathfrak u})}\det(p|_{\mathfrak u})=1$. The compact invariance of the Levi form follows after taking $n$-th powers. Infinitesimal invariance follows from the conjugation identity for the trace character.
9. Translation by a scalar Lie algebra character $t\chi$ sends an enveloping generator $X$ to $X+t\chi(X)1$ and is inverted by translation by $-t\chi$. The character $\chi=\tfrac12\operatorname{tr}_{\mathfrak u}(\operatorname{ad}(-))$ vanishes on the positive Levi root spaces. Indeed, the regular element defining the positive roots acts invertibly on the positive root subalgebra, and the inflated character on the parabolic kills brackets. Thus translation preserves the right ideal generated by the positive Levi root spaces. Transport the opposite Harish–Chandra projection by translation on the Levi enveloping algebra and inverse translation on the Cartan enveloping algebra. Combining the translated action with evaluation at the shifted Cartan weight gives the stated infinitesimal character. $\square$

10. Group the roots in a nonempty nilradical word by their multiplicities. Their sum has the form excluded by the Weyl orbit argument. For a finite family of words, the differences of their shifted central characters from the unshifted character are nonzero linear functionals on the enveloping center. Over $\mathbb C$, a finite union of proper linear subspaces is proper. An element outside the kernels of those differences yields the stated simultaneous separation.

**Scope.** The calculation verifies the root inequalities along the nilradical half-sum deformation. The trace realization and polynomiality hold on the normalized opposite enveloping family. Comparing the deformed forms after passing to cohomologically induced modules is a further step. [Knapp–Vogan, Theorems 0.50 and 0.51](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

