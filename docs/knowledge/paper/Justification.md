# Deductions from the external theorems

The numbers refer to the [catalogue of assumptions](admissions.md). An external assumption can be a specialization of a theorem or the simultaneous realization of several published statements in specified coordinates. The references below identify the mathematical inputs. The [printed assumptions](../../../lean/verification/axiom-statements.txt) specify exactly what is granted in Lean. A deduction proved below in mathematical notation is identified separately from its formal counterpart.

| Entry | Mathematical argument |
| --- | --- |
| 1 | [Real forms](#real-forms) |
| 2 | [Good range](#good-range) |
| 3(a)–(b) | [Complex parameters](#complex-parameters) |
| 4 | [The scalar circle](#the-scalar-circle) |
| 5 | [The Cartan involution](#the-cartan-involution) |
| 6(a)–(b) | [Fine parameters](#fine-parameters) |
| 6(c) | [The retained orthogonal factor](#the-retained-orthogonal-factor) |
| 7 | [Quaternionic parameters](#quaternionic-parameters) |
| 8(a)–(c) | [Associated parabolics](#associated-parabolics) |
| 9 | [The relative scalar](#the-relative-scalar) |
| 10 | [The positive image](#the-positive-image) |
| 11 | [Unitary induction on a face](#unitary-induction-on-a-face) |
| 12(a) | [The full real group](#the-full-real-group) and [restriction to the positive component](#restriction-to-the-positive-component) |
| 12(b) | [The quaternionic group](#the-quaternionic-group) |
| 12(c) | [The real group in dimension two](#the-real-group-in-dimension-two) |
| 12(a)–(b) | [The comparison with one factor](#the-comparison-with-one-factor) and [the sign in Proposition 9.2](#the-sign-in-proposition-92) |

## Real forms

**Lemma.** Assume the classification of real simple Lie algebras with simple classical complexification. Then the alternatives in [RealMatrixForm](../../../lean/AlgebraicFPP/ClassicalMatrixRealForms.lean#L31) suffice for the noncomplex part of Theorem 1.1.

**Proof.** The compact form has negative definite Killing form, so its Cartan involution can be taken to be the identity. For type $`A`$ the noncompact real forms are the real, quaternionic and indefinite Hermitian forms of the special linear algebra. On the defining complex space these are respectively the fixed algebras of a real structure, of conjugation by a quaternionic structure, and of the negative Hermitian adjoint for a form of signature $`(p,q)`$. In type $`C`$ one has the split form and the quaternionic signature forms. Types $`B,D`$ give the signature forms and, in type $`D`$, the quaternionic orthogonal form. In the signature case write the dimensions $`2a+\epsilon,2b+\delta`$ with $`\epsilon,\delta\in\{0,1\}`$ and interchange the two sides if necessary. This gives $`\epsilon\leq\delta`$. The real split algebra $`\mathfrak{sl}(2,\mathbb R)`$ is $`\mathfrak{sp}(2,\mathbb R)`$, which explains the rank bound in the real special linear alternative.

The construction of a [compatible Cartan involution](../../../lean/AlgebraicFPP/RealFormCoordinates.lean#L92) takes place after the choice of the real algebra. In particular the classification need not identify a chosen maximal compact subgroup of a specified finite cover. $`\square`$

See [Knapp, §VI.10](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=427) for the enumeration, and [K86, Appendix C](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=12) for the classical coordinates. The use of the classification is confined to the [reduction by real forms](../../../lean/AlgebraicFPP/Paper.lean).

## Good range

**Lemma.** For a simple inducing module $`Z`$ in the strictly good range, irreducibility and nonvanishing of the normalized left functor in degree $`S`$ imply the same conclusions for the normalized right functor in degree $`S`$.

**Proof.** The shift is $`\xi\mapsto\xi+\rho(\mathfrak u)`$ in both normalizations. The strictly good inequalities imply the weak inequalities. In the weakly good range the [middle comparison](../../../lean/AlgebraicFPP/LeftWeaklyGood.lean) identifies the two objects. Transport nonvanishing and irreducibility along this isomorphism. This is the implication used by [LeftGoodRangeTheorem.right](../../../lean/AlgebraicFPP/ClassicalLeftInduction.lean#L28). $`\square`$

[Knapp–Vogan, Theorem 0.50](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=32) supplies the left assertion. It is used on strict inequalities. [Theorem 2.3](../../../lean/verification/README.md) applies to the selected subquotient under its own hypotheses, independently of this assertion.

## Complex parameters

**Lemma.** For a complex spherical factor with real diagonal exponents $`\nu_1\geq\cdots\geq\nu_s`$, the gap condition in Lemma 9.1 is the gap condition of the first complex parameter in [Dong–Wong, §4](https://arxiv.org/pdf/2407.16512#page=11).

**Proof.** Write the split character on a complex coordinate as $`z^a\bar z^a`$. On the positive real axis it has exponent $`2a`$. Thus the first complex parameter is $`\xi_i=\nu_i/2`$. For each $`1\leq i<s`$,
```math
  \nu_i-\nu_{i+1}>2\quad\Longleftrightarrow\quad
  \xi_i-\xi_{i+1}>1.
```
The complexified compact algebra is diagonal in the sum of the two complex summands. Its conjugation action on the trace-zero matrices is the adjoint type. This identifies the type on which the spherical assertion gives a negative vector. The [conversion of exponents](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean) and the [resulting assertion](../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L189) use precisely these coordinates. $`\square`$

Entry 3(a) uses the general complex result. The hypothesis excluding proper weakly good induction also excludes proper good induction. A finite central isogeny induces an isomorphism of Lie algebras. Under inflation each occurring compact type is pulled back with its entire multiplicity space, and the tensor factor $`\mathfrak p`$ is unchanged. The [central-cover argument](../../../lean/AlgebraicFPP/ClassicalCases.lean) therefore preserves the signs.

## The scalar circle

**Lemma.** An integral scalar twist of a unitary group preserves the first-level test.

**Proof.** The twist adds the same scalar to all coordinates of the highest weight and of the infinitesimal character. Every coroot annihilates this added vector. Weights occurring in one irreducible module have the same central component. Consequently the change in their squared shifted compact norms is constant throughout the module. The lowest types therefore correspond. Since the scalar circle acts trivially on $`\mathfrak p`$, their tensor neighbors correspond as well. Tensoring a Hermitian form with a positive norm on the twisting line preserves both signs. Twisting the inducing representation by the restriction of the same character commutes with normalized induction, and the weakly good inequalities are unchanged. $`\square`$

The [assertion in scalar degrees](../../../lean/AlgebraicFPP/UnitaryDegrees.lean#L28) is the unitary result of [Wong, §§6–7, Lemma 7.2 and the proof of Conjecture 2.15](https://doi.org/10.1016/j.aim.2024.109584), used in the degree compatible with the finite central intersection. The argument compares extensions of the same special unitary representation. It does not require a nonintegral determinant power.

## The Cartan involution

**Lemma.** On a simple complex Harish–Chandra module $`X`$ a $`K`$-equivariant isomorphism to the Cartan twist can be chosen involutive.

**Proof.** The square of such an isomorphism $`T`$ commutes with $`\mathfrak g`$ and $`K`$. By Schur’s lemma it equals $`c\,\mathrm{id}_X`$ for some $`c\in\mathbb C^\times`$. Choose $`a\in\mathbb C`$ with $`a^2c=1`$. Then $`aT`$ is the required involution. Conversely, an involution is invertible. $`\square`$

The role of real infinitesimal character is in [Davis–Mason-Brown, Lemma 2.4](https://arxiv.org/pdf/2411.01372#page=7). The [formal conversion](../../../lean/AlgebraicFPP/IntegralInvolutiveCriterion.lean) is restricted to the residual signature pairs.

## Fine parameters

**Lemma.** A prescribed Langlands constituent of a weak standard module in dominant order is a quotient of that module, provided the unitary induction in the zero Levi is a finite direct sum of simple tempered modules.

**Proof.** Group equal real exponents in the zero Levi. Choose the tempered summand specified by the Langlands parameter. Its inclusion has a retraction. Inducing the retraction gives a surjection onto its ordinary standard module. The remaining real parameter is strictly positive on the outer radical. Compose with the Langlands quotient of this standard module. This argument applies also to the trivial outer parabolic. $`\square`$

The fine datum comes from [Salamanca-Riba–Vogan, Propositions 4.1(c), 4.2 and Theorem 4.3](https://arxiv.org/pdf/math/9811189#page=22). The preceding argument uses [Adams–van Leeuwen–Trapa–Vogan, (6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31). The prescribed constituent is essential. Nothing in the argument asserts that every composition factor of a standard module is a quotient.

For the split symplectic case retain the compact and continuous coordinate of **each** block. A common sign change of the two coordinates leaves $`(|c|,\mathrm{sgn}(c)v)`$ invariant. At an absolute content $`a>0`$, the smaller of the two row multiplicities counts the planes. After subtraction of the content each plane contributes deviations $`t,-t`$ and each unmatched entry contributes zero. Removing just the unmatched zeros, taking absolute values and halving the multiplicities recovers the plane exponents, including zero. Two opposite entries contribute a product of signs equal to one on a line reflection. The unmatched entries account for the remaining parity. See the [recovery of the signed coordinates](../../../lean/AlgebraicFPP/SignedCartanRecovery.lean) and the [calculation of the line characters](../../../lean/AlgebraicFPP/OrdinaryCartanLabels.lean). The [ordinary correspondence](../../../lean/ClassicalFPP/ExternalSymplecticParameters.lean#L196) uses the resulting multiset of pairs.

## The retained orthogonal factor

Write $`G'=\mathrm{SO}_0(c+d,c)`$ up to interchange of the rows. Retain $`r`$ discrete planes and $`f=c-2r>0`$ real lines. The plane of least absolute degree $`\ell_a`$ contributes $`(\ell_a-1)/2\pm y_a`$ in the compact orientation. The other entries are the signed line parameters and the compact string for the trivial $`\mathrm{SO}(d)`$-module. The [matched indexing](../../../lean/AlgebraicFPP/IntegralMatchedLabels.lean) keeps these parameters attached to their own blocks. Entry 6(c) supplies the initial quotient with this indexing and a choice of inducing frame.

**Proposition.** With entries 5, 6(c), 8(c) and 11, the integral projection of §§6.2–6.3 holds when the common full rotation acts trivially.

**Proof.** The triviality of the common full rotation is the condition for the projected integral calculation. Applying the integral assertion to a double cover before taking that quotient would require a compact product decomposition which need not exist. The [descent formulation](../../../lean/AlgebraicFPP/PrincipalDescent.lean#L28) keeps the condition explicit.

In the coefficient of entry 6(c) the compact variables satisfy
```math
  \prod_{a=1}^r\det(g_a)\prod_{i=1}^f s_i=1,\qquad
  g_a\in O(2),\quad s_i\in\{1,-1\}.
```
The large row is trivial. Each plane has circle degrees $`\pm(\ell_a+2b)`$ for $`b\geq0`$. Its functional extracting the coefficient at $`+\ell_a`$ annihilates the raising operator because degree $`\ell_a-2`$ is absent. The tensor product of the functionals is nonzero on the tensor of the extremal vectors. On the Lie algebra the coefficient action is the sum of the plane actions, with the real twists contributed by the inducing character. These are the [coefficient actions, compact positions and extremal functional](../../../lean/AlgebraicFPP/IntegralTensorDeformation.lean) used in [series_of_ordinary_coefficient](../../../lean/AlgebraicFPP/IntegralTerminalSeries.lean#L79).

The unitary decomposition on a face and the restriction of the positive operator are described below. The [elementary wall calculations](../../../lean/AlgebraicFPP/IntegralFlagSeparation.lean) exclude the kernel on the detecting types. Compact multiplicity one then identifies the [selected initial quotient](../../../lean/AlgebraicFPP/IntegralSeriesFromParameter.lean) with the given simple factor. The [two orders of the retained rows](../../../lean/AlgebraicFPP/IntegralProjectedDeformation.lean#L84) give the same conclusion. Applying the sign comparison on the retained factor gives the [integral projection](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40). $`\square`$

The [deduction with all four inputs as hypotheses](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L12) is independent of their admission. The [detailed comparison](../../../lean/verification/IntegralOrdinaryReferences.md) gives the action of the weak integral on compact-finite vectors.

## Quaternionic parameters

**Lemma.** For a quaternionic factor $`\mathrm{Sym}^k(\mathbb C^2)\,\mathrm{Nrd}^x`$ the parameters of [Li–Paul–Tan–Zhu, (2.9)](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=6) are $`\mu=k+1`$ and $`\nu=2x`$.

**Proof.** The compact degree is $`\mu-1`$. For $`r>0`$ the reduced norm of $`r`$ is $`r^2`$, so the real diagonal character is $`r^{2x}`$. The infinitesimal character on this block is
```math
 \left(\frac{\nu+\mu}{2},\frac{\nu-\mu}{2}\right).
```
In compact orientation both contents are $`\mu/2`$ and the deviations are $`x,-x`$. Hence the two entries at content $`a`$ removed in passing to the enlarged discrete datum require the label $`2a`$ at exponent zero. This is the convention in (2.11) and the proof of (5.7). $`\square`$

The paragraph following Definition 2.10 permits failure of the final parity condition F-2 for the **enlarged** datum. The module is realized as a submodule there, which suffices for a subquotient in some chamber. See the [zero-parameter calculation](../../../lean/AlgebraicFPP/QuaternionicZeroLabels.lean) and the [simultaneous matching of both coordinates](../../../lean/AlgebraicFPP/QuaternionicCartanLabels.lean).

## Associated parabolics

Fix a linear real reductive group, a Levi subgroup $`M`$, a discrete series representation of $`M`$ modulo its split center, and parabolics $`P,Q`$ with Levi $`M`$. Use normalized induction. Identify the compact pictures for varying exponents by restriction to the maximal compact subgroup. The relative operator below is the operator between associated parabolics, before any Weyl translation.

**Lemma.** Suppose that the real part of the inducing exponent is nonnegative on the coroots positive for $`P`$ and negative for $`Q`$. In the normalization of [Arthur, Theorem 2.1, (R2)–(R4), (R6)–(R7)](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10), the normalized comparison from $`P`$ to $`Q`$ is regular there on each compact type. A common twist extending to the Levi of an adjacent comparison does not affect that comparison in the compact picture.

**Proof.** Choose a minimal chain of adjacent parabolics from $`P`$ to $`Q`$. The crossed reduced roots are precisely the roots separating the two chambers. Multiplicativity reduces the assertion to each adjacent pair. By induction in stages the operator for that pair acts on the values in the corresponding Levi. A character extending to this Levi is trivial on the integrating unipotent subgroup. Thus the adjacent operator depends only on the crossed parameter, with the other inducing data fixed.

For positive real part [Harish-Chandra’s convergence theorem, as stated in Wan, Proposition 2.6.1](https://sites.rutgers.edu/chen-wan/wp-content/uploads/sites/518/2020/08/Thesis.pdf#page=30), gives absolute convergence. On a sufficiently small closed interval of positive real parts the sum of the bounds at its two endpoints is integrable and bounds each intermediate integrand in absolute value. Hence the integral is holomorphic. The normalizing scalar has neither zero nor pole there by (R7).

At a purely imaginary crossing the normalized comparison is unitary at generic imaginary parameters by the inverse and adjoint equations. A matrix entry on a fixed compact type is rational in the one crossed parameter by (R6). A pole on the imaginary axis would contradict boundedness along that axis. Each adjacent factor therefore has a regular value, which proves the assertion by multiplication. $`\square`$

**Restriction in stages.** For an inclusion $`i:T\hookrightarrow U`$ of tempered coefficients, write $`I_P(i)`$ for the induced inclusion, and write $`J^U_{Q|P}`$ for the unnormalized integral with coefficient $`U`$. In the region of absolute convergence application of $`i`$ commutes with the integral. Hence
```math
 J^U_{Q|P} I_P(i)=I_Q(i)J^T_{Q|P}.
```
This equality continues meromorphically. In using it for normalized operators one must use the same scalar on the selected copy of $`T`$ on the two sides. For example, if the scalar for $`U`$ is specified summand by summand, its restriction to this copy must be the scalar used for $`T`$. With this compatibility the identity holds at every common regular value. The factorization on inducing values is [Knapp–Stein II, Proposition 7.5 and (7.10)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=36). In particular a vanishing active restriction has zero integral on that restriction. For the integral orthogonal family, see the [action on compact coefficients](../../../lean/verification/IntegralOrdinaryReferences.md) and the [factorization proof](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean).

The three parts of entry 8 specify compatible families, including their evaluation conventions. Regularity alone does not determine a scalar or a constituent. No use of the linear group argument here discharges the three hypotheses concerning the genuine series in §7.

## The relative scalar

**Lemma.** In the positive relative comparisons of entry 9 the standard integral acts on the indicated least active degrees by the same nonzero scalar, independently of the inactive vectors.

**Proof.** For the trivial circle character the least absolute degree is zero. For the odd character both degrees $`1,-1`$ occur. The integral between opposite parabolics has the same coefficient on these latter two lines. Indeed, before Weyl translation, changing the integration variable to its negative interchanges their integrands and preserves the measure. After Weyl translation one must include the two circle character values of the translating element. See [Adams–van Leeuwen–Trapa–Vogan, pp. 62–63](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=62).

For a plane whose first absolute degree is $`k`$, a three-dimensional rotation type of degree $`j`$ contains a permitted circle weight only if $`j\ge k`$. At $`j=k`$ its two extreme lines form one copy of the prescribed plane representation. At the symplectic end the scalar holomorphic lowest type is $`(A,\ldots,A)`$ of length $`m`$. The remaining compact weights occur in its tensor products with symmetric powers of the symmetric square. In particular every coordinate of each highest weight is at least $`A`$. By [unitary interlacing, Molev, Theorem 2.1](https://arxiv.org/pdf/math/0211289#page=10), the first $`m`$ coordinates of an extending dominant weight satisfy the same lower bounds. For $`A>m`$ and $`\eta_i\ge A`$ for $`1\le i\le m`$ one has
```math
 N_m(\eta)-N_m(A^m,m)
 =\sum_{i=1}^m(\eta_i-A)(\eta_i+A+2m+4-4i)+(\eta_{m+1}-m)^2\ge0 .
```
Each second factor in the sum is positive. Thus the unique minimizer is $`(A^m,m)`$.
For the weight $`\lambda=(A^m,A-1)`$ the difference is $`(A-1-m)^2`$. Hence the two conditions in
[entry 9](admissions.md#9-relative-lowest-degrees) are equivalent to $`A=m+1`$ and $`b_p\equiv m\pmod2`$.
If the row $`\beta`$ of length $`m`$ interlaces $`\lambda`$ and $`\beta_i\ge A`$, then
$`A=\lambda_i\ge\beta_i\ge A`$ for every $`i\le m`$. This leaves exactly $`(A^m)`$,
with multiplicity one by the branching rule.

The positive comparison is nonzero on the lowest types by [Adams–van Leeuwen–Trapa–Vogan, Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83). On each multiplicity-one type compact equivariance makes the comparison scalar under the fixed identifications. The circle calculation identifies the two scalars when both signs occur. The active integral is tensored with the identity on all inactive factors by (7.10) above. Uniqueness up to scalar of the positive opposite comparison completes the proof. $`\square`$

## The positive image

**Proposition.** Suppose a coarse normalized standard module has strictly positive exponent on the radical and irreducible tempered coefficient $`T`$. The image of a nonzero standard comparison to the opposite induction is the Langlands quotient associated to $`T`$ and that exponent.

**Proof.** In the positive chamber [Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1, (6.4), Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) identify the unique quotient and its opposite realization. By [Proposition 14.2](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83) the nonzero comparison has this image. If $`T`$ is given as a summand of a zero-exponent induction, first project onto that copy and apply the preceding restriction identity. The quotient statement now applies to that copy. $`\square`$

The hypothesis of simplicity here concerns the selected tempered representation. In particular the assertion does not identify the sum of the images for distinct tempered summands with a simple module.

## Unitary induction on a face

**Lemma.** For the integral discrete coefficients of entry 11, after removing the common real twists of the equal-exponent blocks the induction in the corresponding Levi admits a positive invariant form.

**Proof.** Each inducing discrete factor is unitary with the residual split parameter zero. The tensor product has its product form. In the compact realization integrate this form over the compact subgroup of the Levi. The modular factor of normalized induction cancels the change of measure. This gives a positive invariant form by the unitary induction construction in [Knapp–Stein II, §1](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf). Its restriction to the compact-finite vectors gives the required form. $`\square`$

For the finite-length admissible module its endomorphisms are determined on a finite sum of finite-dimensional generating isotypic spaces. The algebra of endomorphisms is therefore finite dimensional. On each compact isotypic space take the orthogonal complement of a submodule. Their algebraic sum is invariant under the Lie algebra by infinitesimal invariance and is a complement for the compact action. These deductions are made in [IntegralUnitaryCommutant](../../../lean/AlgebraicFPP/IntegralUnitaryCommutant.lean).

## The full real group

Let $`X`$ be an irreducible Hermitian module for the identity component, with trivial extension to positive scalars. Let $`r`$ be a reflection. Two distinctions enter the use of [Vogan, §§5–6 and Proposition 10.2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=27).

**Lemma.** In applying Proposition 10.2 one may require a Hermitian form on the full module. If a reflection on an extension reverses the sign of the form, indefiniteness already holds on the lowest level.

**Proof.** If the conjugate module $`X^r`$ is inequivalent to $`X`$, the representation induced across the two components restricts to $`X\oplus X^r`$. The orthogonal sum of the form and its conjugate is invariant under the interchange of the summands. If $`X^r\simeq X`$, normalize the intertwiner for $`r`$ to have square one. By Schur's lemma the pullback of the form is $`c`$ times the form with $`c`$ real and $`c^2=1`$. For $`c=1`$ it extends. For $`c=-1`$ a nonisotropic lowest-type vector and its reflection have opposite signs. Such a vector exists because a nondegenerate invariant form is nondegenerate on each isotypic component for the compact group. Reflection preserves the lowest-type norm. This proves the lemma. $`\square`$

The [extension of the form](../../../lean/AlgebraicFPP/RealFullHermitian.lean) and the [choice of branch](../../../lean/AlgebraicFPP/RealSpectralTransfer.lean) precede application of the correspondence. There is no assertion of symmetry of each parity list for an arbitrary non-Hermitian extension.

For a full Hermitian module write $`T_k`$ for the list of half real diagonal exponents on the complex factor with plane degree $`k\ge2`$, and $`S_\epsilon`$ for the exponents of the real characters $`\mathrm{sgn}^\epsilon|\cdot|^x`$ of parity $`\epsilon`$. A discrete plane of degree $`k`$ has angular exponent $`k-1`$. The two coordinates in [Vogan, (5.18)–(5.24)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=11) therefore contribute
```math
 \bigl(T_k+(k-1)/2\bigr)\ \sqcup\ \bigl(T_k-(k-1)/2\bigr).
```
The real characters contribute $`S_0\sqcup S_1`$. Here $`L+t`$ denotes translation of every term of a multiset $`L`$ by $`t`$, with all multiplicities retained. [RealLeviSpectrum](../../../lean/AlgebraicFPP/VoganRealSpectrum.lean) uses one exponent vector for this inducing character, the ordinary quotient, and the full Levi correspondence.

## The quaternionic group

The reduced norm gives $`\mathrm{GL}(n,\mathbb H)=\mathbb R_{>0}\times\mathrm{SU}^*(2n)`$, with scalar component $`\mathrm{Nrd}(g)^{1/(2n)}`$. Extension by the trivial character preserves the form and the pairings with all coroots. For a positive compact entry $`k`$ the angular exponent is $`k+1`$ by [Vogan, (5.29)–(5.31)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=16). If $`T_k`$ and $`S`$ denote half the respective real diagonal exponents on the complex factors and on the quaternionic zero block, the contributions are
```math
 \bigl(T_k+(k+1)/2\bigr)\sqcup\bigl(T_k-(k+1)/2\bigr),
 \qquad (S+1/2)\sqcup(S-1/2).
```
The second pair is the infinitesimal character of the scalar quaternionic line with the common twist added. This gives the second row of (25). See [VoganQuaternionicSpectrum](../../../lean/AlgebraicFPP/VoganQuaternionicSpectrum.lean).

## The comparison with one factor

For either field, let $`Y`$ be the entire almost spherical Levi correspondent. Normalize its invariant Hermitian form and the ambient form to be positive on the respective lowest types. For a compact type $`\tau`$ with an invariant positive inner product, let $`q_\tau`$ denote the dimension of a maximal negative definite subspace of its multiplicity space, with form given by the trace over $`\tau`$. The trace and the trace divided by $`\dim\tau`$ have the same negative index.

**Proposition.** Suppose a spherical factor $`J`$, with the angular character removed, has small compact type $`\tau`$. Restore the character and tensor with the lowest characters on the other factors to obtain $`\omega`$. For the corresponding ambient type $`\sigma`$ of [Vogan, Definition 9.3 and Corollary 9.4](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=26), one has
```math
 q_\sigma(X)\ \geq\ q_\omega(Y)\ \geq\ q_\tau(J).
```

**Proof.** The first inequality is [Vogan, Proposition 10.2(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=27), applied to the full Levi. For the second write the representation space of $`Y`$ as that of $`J`$ tensored with a complementary space $`W`$, including the character twist in the action. Choose a positive vector $`w`$ on the tensor product of the other lowest lines. Write $`H`$ for the form on $`J`$ and $`D`$ for the form on $`W`$. Under the chosen identification the full form is $`aH\otimes D`$ for $`a>0`$, by uniqueness of the invariant form and positivity on the product lowest type.

Let $`p`$ be projection of the compact Levi onto the selected factor, $`\chi`$ its restored character and $`\psi`$ the character of the line spanned by $`w`$. Then $`\omega=\chi\psi\cdot(\tau\circ p)`$. The map
```math
 f\longmapsto \bigl(u\longmapsto f(u)\otimes w\bigr)
```
is linear and intertwines the indicated compact actions. It is injective since $`w\ne0`$. Summing the values of the form over an orthonormal basis of the space of $`\tau`$ multiplies its trace form by $`aD(w,w)>0`$. Every negative definite subspace retains its dimension and sign. This proves the second inequality. $`\square`$

The [tensor comparison](../../../lean/AlgebraicFPP/LeviNegativeIndex.lean) and [its application](../../../lean/AlgebraicFPP/VoganLeviComparison.lean) give the single-factor inequality in [FullLevi.Block.transfer](../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L71). The [ordered factors](../../../lean/AlgebraicFPP/VoganAngularTransfer.lean) all belong to the same full Levi. Entry 12 assumes the compatible full correspondence, including the compact labels. It does not assume this second inequality.

**Identification of the type.** Let $`\mu`$ be the lowest partition with trailing zeros and $`c_j=\#\{i:\mu_i\ge j\}`$. Number the rows from one. In [Vogan, Definition 7.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=22) the selected index is one. The small types relative to the lowest characters have highest weights $`(1,0,\ldots,0,-1)`$, $`(1,1,0,\ldots,0)`$ and $`(2,0,\ldots,0)`$ over $`\mathbb C,\mathbb H,\mathbb R`$ respectively. The last convention first takes trivial real parity. Applying Lemmas 8.8 and 9.1 gives the following changes.

| Factor | Ambient label |
| --- | --- |
| Complex, equal entries $`k`$ | Increase row $`c_{k+1}+1`$ and decrease row $`c_k`$ by one. |
| Quaternionic, zero entries | Insert one in each of rows $`c_1+1,c_1+2`$. |
| Real, trivial parity | Replace $`(\gamma,1^{q_1})`$ by $`(\gamma,2,1^{q_1})`$, where $`\gamma`$ consists of the plane degrees. |
| Real, odd parity | Complement the first column in the ambient dimension, apply the preceding real change, and complement the first column again. |

The two complements amount to twisting both types by the determinant. The [row identities](../../../lean/AlgebraicFPP/VoganSmallTypes.lean) and [selection proof](../../../lean/AlgebraicFPP/VoganSelectedRow.lean) verify the labels and the lower bound of two on the size of the selected factor. For a complex factor with real exponents $`\nu`$ the first complex parameter is $`\nu/2`$. The [adjoint calculation](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean) therefore uses a gap greater than two in $`\nu`$.

## The sign in Proposition 9.2

**Proposition.** In the real and quaternionic settings of [Proposition 9.2](../../../paper/FPP_Classical.pdf#page=64), suppose the module is not properly weakly good induced, the character lies outside the fundamental parallelepiped and the form is positive on the chosen lowest type. A compact type in the tensor product of that type with the noncompact tangent representation contains a negative vector.

**Proof.** Suppose every spherical factor satisfies the corresponding gap bound. In the notation of (25) successive entries of $`T_k,S_\epsilon,S`$ differ by at most $`1,1,2`$, respectively. For adjacent entries $`s\ge s'`$ of $`S`$ the successive gaps in the four entries $`s\pm1/2,s'\pm1/2`$ are at most $`\max(1,s-s'-1)\le1`$. Thus each translated complex list and each residual contribution has successive gaps at most one.

By Hermiticity the spectrum is invariant under negation. Choose a gap of width greater than one with midpoint $`h\ge0`$. Define $`f(t)=\mathbf1_{t>h}-\mathbf1_{t<-h}`$. The gap and its negative imply that $`f`$ is constant on each indicated list. It vanishes on the residual contributions and has opposite values on the conjugate lists. Consequently $`z_i=f(\Lambda_i)`$ defines a compact Cartan direction. The two sides of the gap give distinct values, so this direction is noncentral. The means of the lists have the same values under $`f`$ as their terms. The description of the angular grading by those means and monotonicity give $`\mathfrak q_a\subseteq\mathfrak q_z`$. Moreover $`z_i>z_j`$ implies $`\Lambda_i-\Lambda_j>0`$. Thus induction in stages and good-range irreducibility realize the module by proper good-range induction, a contradiction.

Apply [Lemma 9.1](../../../lean/AlgebraicFPP/SphericalLemma91.lean) to a factor violating its bound, using [the complex case](../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L189) when required. The preceding comparison gives $`q_\sigma(X)>0`$. For the quaternionic group the two changes in the table are extremal weights of the primitive second exterior power. For the orthogonal group take the componentwise minimum of the two partitions in the complex case and the source itself in the real case. The two horizontal strips have total size two. In the complex case equality of the source column bound forces both residual multiplicities to vanish, and the final part of the minimum is one of the two final parts. In the real case the target column sum is $`N-q_0+2\le N`$ since $`q_0\ge2`$ after the possible determinant twist. Thus [Okada, Corollary 3.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i4p43/pdf#page=12) applies. The changed partition differs from the source, so the constituent is in the traceless symmetric square. This proves the assertion. $`\square`$

The formal statements are [Proposition 9.2 over the reals](../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L34) and [over the quaternions](../../../lean/AlgebraicFPP/GeneralLinearProposition.lean#L113). Their [printed hypotheses](../../../lean/verification/theorem-statements.txt#L142) include the respective compact and Cartan coordinates. The identification of the selected spectrum uses Theorem 2.3 in the [real](../../../lean/AlgebraicFPP/RealSelectedTransfer.lean#L70) and [quaternionic](../../../lean/AlgebraicFPP/QuaternionicSelectedTransfer.lean#L69) proofs. The signature inequality for the full Levi is Vogan’s Proposition 10.2(b).

### The prescribed orthogonal type

**Lemma.** Write $`N=2n+\varepsilon`$ with $`\varepsilon\in\{0,1\}`$ and $`N\ge3`$. Let $`V_\mu`$ be the given lowest $`\mathrm O(N)`$-type. In the preceding proof one may use a partition with first column of length at most $`n`$ in (25) and retain $`V_\mu`$ in the conclusion.

**Proof.** Write $`c_j(\mu)`$ for the length of the $`j`$-th column. If $`c_1(\mu)\le n`$, take $`\nu=\mu`$. Otherwise put $`\chi=\det`$ and let $`\nu`$ label $`\chi\otimes V_\mu`$. Its first column has length $`N-c_1(\mu)\le n`$, and its other columns are unchanged. In particular the number $`N-c_2(\mu)`$ of inducing parameters is unchanged. The two types agree on $`\mathrm{SO}(N)`$, and [the restricted row](../../../lean/ClassicalFPP/SectionNineRestrictionRows.lean) is the same for both.

Write $`Z`$ for the full orthogonal extension and $`B`$ for its invariant Hermitian form. The differential of $`\chi`$ vanishes. On the compact group, $`\chi`$ takes values in $`\{1,-1\}`$ and is unchanged by the real conjugation. Thus [the same form](../../../lean/AlgebraicFPP/DeterminantExtension.lean#L85) is invariant on $`\chi\otimes Z`$. For a restriction with two summands, the map given by the two coset representatives changes by $`(v,w)\mapsto(v,-w)`$ and remains bijective. The original positive vector belongs to the $`\nu`$-isotypic subspace of the twist.

Apply the preceding result to the twist. If $`V_\theta`$ is the resulting negative type, tensor the inclusion $`V_\theta\hookrightarrow V_\nu\otimes W_{\mathbb R}(N)`$ with $`\chi`$. Since $`\chi^2=1`$, the target becomes $`V_\mu\otimes W_{\mathbb R}(N)`$. The [simultaneous transport of the isotypic subspaces](../../../lean/AlgebraicFPP/DeterminantSigns.lean#L42) carries the negative vector to the $`\chi\otimes V_\theta`$-isotypic subspace of $`Z`$, with its value under $`B`$ unchanged. This proves the assertion. $`\square`$

The [formal statement](../../../lean/AlgebraicFPP/RealPrescribedProposition.lean#L31) and its [printed hypotheses](../../../lean/verification/theorem-statements.txt#L445) use $`\nu`$ in the spectrum and $`\mu`$ in both sign assertions.

## The real group in dimension two

**Notation.** We divide $`\mathrm{GL}(2,\mathbb R)`$ by the positive scalars, which removes the common translate of its infinitesimal character. In an isotropic basis the two components of the complexified compact group consist of $`\mathrm{diag}(z,z^{-1})`$ and its product with the interchange of the two basis vectors, for $`z\in\mathbb C^\times`$. By [Vogan, Proposition 5.17](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=13), the absolute circle degree $`k`$ determines the representation when $`k>0`$. When $`k=0`$ the sign on the interchange distinguishes the two characters. There are no compact roots, so a lowest type minimizes $`k`$.

**Lemma.** Suppose $`X`$ satisfies the hypotheses of [entry 12(c)](admissions.md#12-the-full-levi-correspondence). If $`k\ge 2`$, then $`X`$ admits a proper realization in the strictly good range.

**Proof.** In [Vogan, (5.18)–(5.23)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=13) the two real coordinates form one plane. Its Levi subgroup before dividing out the positive scalars is $`\mathbb C^\times`$. Its character is $`(z/|z|)^{k-1}`$, since the positive scalars act trivially. This unitary character is basic by [Definition 3.7](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=6). The real parabolic step of Definition 6.15 is the identity. [Theorem 6.18(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20) therefore gives simplicity of the induced module. [Theorem 6.19(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=21) gives $`X`$ as a subquotient of that same module. This application uses unitarity of the inducing character.

By [Lemma 6.9 and Definition 6.11](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=18), Vogan includes the half-sum shift in the angular parameter. The sole radical root $`\beta`$ is noncompact. In our convention the inducing character has value $`k-2`$ on $`\beta^\vee`$. Since $`\beta(\beta^\vee)=2`$, the [half-sum has value one](../../../lean/AlgebraicFPP/RealTwoInduction.lean#L38), and
```math
 \langle\xi+\rho(\mathfrak u),\beta^\vee\rangle=(k-2)+1=k-1>0 .
```
A simple subquotient of a simple module is isomorphic to the module. This proves [the asserted realization](../../../lean/AlgebraicFPP/RealTwoInduction.lean#L68). $`\square`$

**Corollary.** [Proposition 9.2 holds in real dimension two](../../../lean/verification/theorem-statements.txt#L397) in the preceding coordinates.

**Proof.** By the lemma, the hypothesis excluding proper weakly good realizations implies $`k<2`$. If the second column of $`\mu`$ were nonempty, the orthogonal bound $`\mu'_1+\mu'_2\le2`$ would force $`\mu_2=0`$ and $`\mu_1\ge2`$. This contradicts $`k<2`$. Thus [the second column is empty](../../../lean/AlgebraicFPP/RealTwoProposition.lean#L30), and both entries of (25) come from real characters. If every parity block satisfied the spherical bound, the separating function in the proof of Proposition 9.2 would vanish on every entry. A separating function for a strict gap assumes two distinct values, a contradiction. The [real-character argument](../../../lean/AlgebraicFPP/VoganRealLines.lean#L38) now applies the signature inequality and the orthogonal two-box rule. $`\square`$

For the connected group in §9.3 the manuscript uses $`\mathrm{SL}(2,\mathbb R)\simeq\mathrm{SU}(1,1)`$. Entry 12(c) is specific to the separate assertion for the full group. It is absent from [Theorem 1.1 and Corollary 10.2](../../../lean/verification/dependencies.txt#L197).

## Restriction to the positive component

**Lemma.** Let $`G=\mathrm{GL}(2m,\mathbb R)`$, $`G^+=\{g:\det g>0\}`$, and let $`P`$ be the parabolic of a flag of planes. For a representation $`E`$ of the Levi, inflated to $`P`$, restriction of normalized induction gives
```math
 \left.\mathrm{Ind}_{P}^{G}(E)\right|_{G^+}
 \simeq
 \mathrm{Ind}_{P\cap G^+}^{G^+}\bigl(E|_{P\cap G^+}\bigr).
```
The identification preserves evaluation at the identity and holds at singular parameters as well.

**Proof.** A reflection in the first plane belongs to $`P`$ and has negative determinant. Hence $`G=P G^+`$. Write $`\sigma`$ for the full covariance action, including the normalizing character, in the convention $`F(pg)=\sigma(p)F(g)`$. For a section $`f`$ on $`G^+`$ set $`F(pg)=\sigma(p)f(g)`$. Two such decompositions differ by an element of $`P\cap G^+`$, so covariance makes this value independent of the choice. Restriction and extension are inverse. Right translation by $`G^+`$ commutes with these maps. The two parabolics have the same radical Lie algebra and the modular characters agree on their intersection.

In the compact picture the same proof uses $`O(2m)=O(2)^m SO(2m)`$. The idempotents $`(1+\det)/2`$ and $`(1-\det)/2`$ separate the components. Extension of a regular function uses the original function on one component and its translate by the fixed reflection, with the prescribed coefficient, on the other. The translates of the extended section span a finite-dimensional space since two translates of a finite-dimensional orbit span suffice. The infinitesimal normalization is unchanged by passage to the scalar quotient. Indeed the central direction acts trivially on the radical, and the equality of the two trace expressions follows from $`\mathrm{tr}(AB)=\mathrm{tr}(BA)`$. On a scalar direction the exponent contribution is a common scalar times $`\sum_i v_i=0`$. This proves the asserted identification on the Harish–Chandra modules. $`\square`$

The [coset identity and extension](../../../lean/AlgebraicFPP/RealSectionRestriction.lean), [regularity](../../../lean/AlgebraicFPP/RealRegularSections.lean), [trace identity](../../../lean/AlgebraicFPP/RealCentralTrace.lean), [normalized evaluation](../../../lean/AlgebraicFPP/RealFullDifferential.lean) and [restriction isomorphism](../../../lean/AlgebraicFPP/RealPlaneInduction.lean) yield the paired-plane formula from the full compact picture. In particular entry 12(a) need not assert the splitting of this restricted series.

**Orientation.** In the induced index-two case the full module is invariant under determinant twist. Uniqueness of the ordinary parameters gives $`S_0=S_1`$ as multisets. Pair lines of opposite parity with the same exponent, retaining repetitions. Each such pair supplies a plane of degree one. Write the ordered degrees as $`\ell_1,\ldots,\ell_m>0`$. The compact intersection $`S(O(2)^m)`$ permits an even number of reversals. The even part requires a weight Weyl-conjugate in type $`D_m`$ to $`(\ell_i+2b_i)_i`$ with $`b_i\ge0`$. For the lowest partition $`\mu^+`$ and the changed partition $`\tau^+`$ in the complex case the total degree is $`\sum_i\ell_i`$ and the last entry remains positive. On reversing the last coordinate of either, the resulting dominant weight $`\kappa`$ satisfies
```math
 \max_{\zeta\in\mathrm{wt}(V_\kappa)}\sum_i\zeta_i
 =\sum_i\kappa_i <\sum_i\ell_i ,
```
because $`(1,\ldots,1)`$ is dominant. Hence neither negatively oriented type occurs on the even side. Reflection gives the odd side. The componentwise minimum interlaces the two positive labels and its last part equals one of their last parts. [Okada, Remark 3.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i4p43/pdf#page=13) gives the signed tensor assertion, and reflection gives its counterpart. For a real change the determinant complement has length $`m-1`$. The restricted type is fixed by reflection, which identifies the two orthogonal summands with their forms. Positivity of the full negative index therefore gives a negative vector on each side.

See [the pairing of the residual lists](../../../lean/AlgebraicFPP/RealResidualLists.lean), [the orientation argument](../../../lean/AlgebraicFPP/RealBalancedPlaneOrientation.lean), and [the two special linear cases of Theorem 1.1](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean).
