# The integral residual assertion on a spin cover

This note concerns the universal assertion [OrthogonalResidualImages](../AlgebraicFPP/OrthogonalResidualImages.lean) in revision `62a9cc04`. The reference is the [70-page manuscript](../../paper/FPP_Classical.pdf), §§2.2, 6, 7 and 10. The [external results](../../docs/knowledge/paper/admissions.md) include the Hermitian criterion used below as item 1.

## The distinction between the two groups

Section 6 (pp. 38–46) starts with $G=\mathrm{SO}_0(P,Q)$ and $K=\mathrm{SO}(P)\times\mathrm{SO}(Q)$. Lemma 6.3 identifies the retained sites and the residual inducing data. Proposition 6.4 moves a prescribed nonempty set of real exponents. The last sentence of §6 (p. 46) treats nongenuine spin modules by descent, using Lemma 10.1 (pp. 67–68). Section 7 treats the genuine modules separately.

The predicate [HasProjectionImages](../AlgebraicFPP/OrthogonalProjectionImages.lean) imposes its integral conclusion on the given compact group, even when the common full rotation $z$ of [SpinTorus](../ClassicalFPP/SectionSevenSpinTorus.lean) is nontrivial. The relevant implications in the nonzero projection case are

```math
\begin{aligned}
&\texttt{IntegralProjectionSigns}\ \Longrightarrow\ \texttt{OrderedSigns}
   \ \Longrightarrow\ \texttt{OrdinarySigns}\\
&\hspace{12mm}\Longrightarrow\ \texttt{OrdinarySeries}
   \ \Longrightarrow\ \texttt{RetainedFactor}.
\end{aligned}
```

The first implication requires a selected parameter. The third requires a matching retained spectrum and a nonempty admissible set of lines. The last implication supplies the map [TailCartan](../ClassicalFPP/SectionSixTailCartan.lean). The proper case of [RetainedFactor](../ClassicalFPP/SectionSixRetainedFactor.lean) requires an **isomorphism of compact Levi groups**, expressed by an isomorphism of complex coordinate Hopf algebras. Its differential must satisfy [ProductCartan.cartan](../ClassicalFPP/SectionSixProductCartan.lean). A tensor factorization of the selected representation after a central covering or quotient does not imply this isomorphism.

## The obstruction

**Lemma.** Let $C$ be a compact Levi group and let $H_i,H_j$ be the normalized infinitesimal generators of two plane rotations in a compact Cartan. Suppose the corresponding doubled circle homomorphisms have the same value $z$ at $-1$, with $z\ne 1$. In the complexified Lie algebra $\mathfrak c$ suppose there are $x,y$ such that

```math
[H_j,x]=x,\qquad [x,y]=H_j,\qquad
\ker(\mathrm{ad}(H_j)-1)=\mathbb C x .
```

There is no product isomorphism $C\simeq C_1\times C_2$ whose first tangent projection $p$ satisfies $p(H_i)=0$ and $p(H_j)\ne 0$.

**Proof.** Write $q$ for the second tangent projection. Since $p([x,y])=p(H_j)\ne0$, we have $p(x)\ne0$. Let $w$ have projections $(p(x),0)$. Applying both projections shows that $[H_j,w]=w$. Thus $w=ax$ for some $a\in\mathbb C$, and the first projection gives $a=1$. Consequently $q(x)=0$ and $q(H_j)=0$. A circle homomorphism with zero differential is trivial. The $i$th rotation therefore gives first component $1$ at $z$, and the $j$th gives second component $1$. This contradicts $z\ne1$. $\square$

The algebraic proof in [SpinLeviObstruction](../AlgebraicFPP/SpinLeviObstruction.lean) first factors the doubled torus through the actual stabilizer quotient. It proves the assertion about a zero differential by the Laurent weight decomposition. [SpinResidualObstruction](../AlgebraicFPP/SpinResidualObstruction.lean) applies the lemma to the two constructors of the actual retained factor. A deleted axis excludes the identity projection.

## A nongenuine example in signature $(6,3)$

**Proposition.** Under the ordinary mathematical interpretation of the Harish–Chandra pairs in the manuscript, the universal integral conclusion of `OrthogonalResidualImages` fails for the double cover of $\mathrm{SO}_0(6,3)$.

**Proof.** Write $G_0=\mathrm{SO}_0(6,3)$, $K_0=\mathrm{SO}(6)\times\mathrm{SO}(3)$, and take the double cover with compact group

```math
K=\frac{\mathrm{Spin}(6)\times\mathrm{Spin}(3)}
        {\langle(-1,-1)\rangle}.
```

Use the usual compact real algebraic group, with its action through $K_0$, the standard plane Cartan and the norm from the Killing form. The group and its complexification are connected. The defining representation gives the required signature action. For an oriented coordinate two-plane with orthonormal basis $e,f$, the Clifford element $\cos t+\sin t\,ef$ covers rotation through angle $2t$. At $t=\pi$ this is $-1$ in the corresponding spin factor. The plane lifts commute and are algebraic circle maps. Their common value in $K$ is $z=[(-1,1)]=[(1,-1)]\ne1$. Complexifying the circles gives precisely the doubled cocharacters.

**The module and its lowest type.** Choose three mutually orthogonal split pairs, leaving a positive definite three-space. The compact centralizer $M$ of the split torus in $K_0$ consists of $\mathrm{SO}(3)$ on this remaining space and the simultaneous signs of the three pairs, with product $1$. Indeed each split pair admits one sign, and the determinant in the negative row forces their product to be $1$. The determinant in the positive row then forces determinant $1$ on the complement.

Put $t=10/3$. In the normalized minimal principal series of §2.3 take the vector representation of this compact $\mathrm{SO}(3)$, trivial signs, and split exponent $(t,0,0)$. Write $V$ for the space of $K_0$-finite vectors. In the compact picture evaluation at the identity identifies the multiplicity space of a type $U$ with $\mathrm{Hom}_M(U,\mathbb C^3)$. The inverse sends $F$ to the map $v\mapsto[k\mapsto F(k^{-1}v)]$. In particular all multiplicities are finite. The type

```math
\mu=(1,0,0\mid 0)
```

occurs exactly once, since the vector representation of $\mathrm{SO}(6)$ restricts to one vector representation on the complementary three-space and three lines. Every occurring type has a nontrivial first factor. In a dominant integral highest weight $(m_1,m_2,m_3\mid n)$ this implies $m_1\ge 1$, $m_2\ge |m_3|$, $n\ge0$. The shifted squared norm is proportional to

```math
(m_1+4)^2+(m_2+2)^2+m_3^2+(n+1)^2.
```

It is minimized at $\mu$. Take the submodule generated by this copy of $\mu$ and divide by the sum of its proper submodules. Every proper submodule misses $\mu$ by generation and multiplicity one. The sum still misses $\mu$ by compact semisimplicity. Thus the quotient $X$ is simple, finitely generated and admissible, and contains $\mu$ as a lowest type. Inflate $X$ to $K$. This is a nongenuine module, meaning that $z$ acts as the identity on $X$. The element $z$ remains nontrivial in the compact group.

**Infinitesimal character and Hermiticity.** The dominant $B_4$ parameter is

```math
\Lambda=(10/3,3/2,0,0).
```

Indeed a highest covector of the inducing $\mathrm{SO}(3)$ composed with evaluation at the identity is killed in the dual by the positive nilradical and the positive compact root of $M$. Its split weight is $-\nu-\rho_A$ in the right-equivariant function convention, where $\nu=(t,0,0)$ and $\rho_A$ is the restricted half-sum with multiplicities. Adding the full half-sum cancels $\rho_A$ and adds $1/2$ to the compact highest weight $1$. The Harish–Chandra projection gives the asserted character, since the Weyl group permits all signs and permutations. The translates of these evaluation covectors separate the compact picture, so the central character holds on the entire induction and hence on $X$. The first simple coroot pairs to $11/6>1$. The Cartan involution is implemented by a lift of $(-I_6,I_3)\in K_0$. Theorem 2.4 consequently gives a nondegenerate invariant Hermitian form on $X$.

**Exclusion of proper weakly good induction.** Suppose such a realization exists. Its nonzero compact grading can be put on the compact Cartan, which is a full Cartan since the ranks are equal. Order the four coordinates and choose signs so that the largest grading value is positive and occurs on a set $S$ of the first $k\ge1$ coordinates. Let $\eta=\lambda_L+\rho(\mathfrak u)$ be the shifted inducing parameter. The [infinitesimal-character formula for normalized cohomological induction](../ClassicalFPP/RightCohomologicalSubquotientCharacter.lean) shows that $\eta$ belongs to the signed permutation orbit of $\Lambda$. For $i\in S$ the short root $e_i$ belongs to the radical. For $i\in S$ and $j\notin S$ both $e_i\pm e_j$ belong to it. Weak goodness therefore implies $\eta_i\ge0$ and $\eta_i\ge|\eta_j|$. In particular the entry $10/3$ occurs in $S$, so

```math
\sum_{i\in S}\eta_i\ \in\ \{10/3,\,29/6\}.
```

On the other hand $\sum_{i\in S}H_i$ is central in the Levi algebra, since all Levi roots annihilate it. Twice this element is the differential of an algebraic cocharacter of the compact Levi by the doubled rotation formula. The central weight of the inducing module on this element is consequently half-integral. The Levi half-sum vanishes on this element and the radical half-sum has half-integral value on it. Thus the displayed sum must belong to $\frac12\mathbb Z$. Neither value does. This argument also covers $k=4$.

**Projection and selection.** The shifted sites are $(5,2,0\mid1)$. In decreasing order the coordinates of $\mu+2\rho_c-\rho$ are $(3/2,-1/2,-1/2,-1/2)$. Projection onto the $B_4$ chamber gives $\lambda_a=(3/2,0,0\mid0)$ by Lemma 6.1, or directly by minimizing squared distance. The choice of sign on the zero site makes no difference. For any allowed choice of positive system, dominance of the shifted sites forces the same ordering, up to the sign of the zero coordinate. Every proper grading whose parabolic contains the associated parabolic must vanish on the last three directions, since both signs of each root on these directions pair to zero with $\lambda_a$. It must be positive on the first. Its compact stabilizer has Lie algebra

```math
\mathfrak{so}(2)\oplus\mathfrak{so}(4)\oplus\mathfrak{so}(3).
```

For the projection parabolic $\rho(\mathfrak u)=\tfrac72 e_1$ and $2\rho(\mathfrak u\cap\mathfrak p)=3e_1$. Indeed the seven positive radical roots are $e_1$ and $e_1\pm e_j$ for the three other coordinates, and the noncompact roots among these are $e_1$ and $e_1\pm e_{\mathrm{bottom}}$. By Theorem 2.3 the selected module has lowest weight $(-2,0,0\mid0)$. The exterior coordinate is central on the Levi, so the shifted selected parameter has first coordinate $-2+7/2=3/2$. Since this parameter represents the infinitesimal character of $X$, the remaining absolute coordinates are $10/3,0,0$ in some order. More explicitly, choose the full positive system in the order of the shifted sites and take the intermediate grading to be the projection itself. The identity [selectedAtProjection_of_grading](../AlgebraicFPP/SelectionAtProjection.lean) gives a witness of the selected parameter. This is the selection used in [IntegralProjectionSigns](../AlgebraicFPP/IntegralProjectionSigns.lean), where the bottom-layer input and the selected parameter are constructed by the projection grading.

**The forced product.** In Lemma 6.3 the lengths are $u=2$, $v=s=1$, hence $c=3$, $d=1$. There are three real lines and no planes or odd lines. The exponents $(10/3,0,0)$ satisfy the retained spectrum identity. The first line by itself is admissible in Proposition 6.4 since $10/3>1/2$ and $10/3-0>1$. Thus the universal integral conclusion would supply an ordinary series. Its Cartan map drops the exterior coordinate and retains the bottom coordinate. On the displayed stabilizer algebra the normalized bottom generator has eigenvalue $1$ on a single root line of $\mathfrak{so}(3,\mathbb C)$ and acts trivially on the other two summands. The opposite root vector can be scaled so the bracket is the generator. Equivalently in $\mathfrak{sl}_2$ take $H=\frac12\,\mathrm{diag}(1,-1)$, $x=E_{12}$ and $y=E_{21}/2$. The lemma now forces $z=1$, a contradiction. $\square$

## Scope of the formal proofs

The proof above uses the Hermitian criterion of Theorem 2.4, item 1 in the catalogue. For the choice of the bottom-layer constituent it uses the existing Theorem 2.3. No assertion about a normalized intertwining operator or about irreducibility of tempered induction is needed for this obstruction.

* [OrthogonalImagesTest](../AlgebraicFPP/OrthogonalImagesTest.lean) proves `incompatible_with_isolated_axis`. Its conclusion is $\neg\,\texttt{OrthogonalResidualImages}$. Its hypotheses include the actual pair and module, the lowest type, absence of a proper weakly good realization, the selected parameter, the spectral identity and admissibility, a nonidentity full rotation, and the rank-one condition on the specified axis for all permitted gradings.
* [SpinSixThree](../AlgebraicFPP/SpinSixThree.lean) proves the content formula, admissibility, the retained spectrum identity for each possible location of the nonzero exponent, and the resulting failure of `OrderedSigns` given the rotation, rank-one and spectral hypotheses. [SpinSixThreeBlock](../AlgebraicFPP/SpinSixThreeBlock.lean) proves the contradiction between the maximal-block inequalities and half-integrality.
* The construction of the concrete compact group, principal series and irreducible constituent, the verification of the representation-theoretic and root-theoretic hypotheses for them, and the identification of the selected parameter above are mathematical arguments in this note. A proof of the **unconditional** negation in Lean would also have to realize these data and verify those hypotheses there.

## The reduction in the order of the manuscript

**Definition.** Let $\widetilde K$ be the compact group for the signature pair, with its doubled plane rotations, and write $z$ for their common value at $-1$. A [quotient by the full rotation](../AlgebraicFPP/CentralRotationQuotient.lean#L22) is a morphism $\pi\colon\widetilde K\to K_0$ of real algebraic groups whose pullback on coordinate algebras is injective, whose differential is an isomorphism and whose kernel on complex points is $\{1,z\}$. In the nontrivial case an irreducible module is called *genuine* if $z$ acts as $-1$, and *nongenuine* if $z$ acts as $1$.

**Lemma (existence of the compact quotient).** Let $\widetilde K$ be a real affine algebraic group of finite type, and let $z\in\widetilde K(\mathbb R)$ be a central involution distinct from the identity $e$. Then the quotient by $\{e,z\}$ has the three properties in the definition above.

**Proof.** Write $B=\mathbb R[\widetilde K]$, let $\sigma f(k)=f(kz)$, and set $A=B^\sigma$. For $f\in A$, the function $(k,l)\mapsto f(kl)$ is invariant under translation by $z$ in either variable, by centrality. The two averaging projections show that it belongs to $A\otimes A$. Inversion preserves $A$ because $z^{-1}=z$ is central. Thus $A$ is a Hopf subalgebra. Decompose a finite set of algebra generators of $B$ into even and odd parts for $\sigma$. The even parts and pairwise products of the odd parts generate $A$, since averaging a polynomial in those generators retains precisely the terms of even total degree in the odd parts.

Choose $u\in B$ with $u(e)\ne u(z)$ and put $t=(u-\sigma u)/(u(e)-u(z))$, $d=t^2\in A$. Then $t(e)=1$ and $\sigma t=-t$. Every odd element $b$ of $B[1/d]$ has $b/t$ invariant. The decomposition into even and odd parts therefore gives
$
B[1/d]\simeq A[1/d][T]/(T^2-d),\qquad T\longmapsto t.
$
Every point over the identity has $d=1$, so the complex fibre consists precisely of $e$ and $z$, distinguished by $t=\pm1$. Each tangent derivation $D$ at the identity of the quotient extends uniquely at $e$ by $D(t)=D(d)/2$. Hence the differential is an isomorphism, and pullback is the inclusion $A\hookrightarrow B$. $\square$

For the usual doubled rotation of a real plane, the value at $-1$ is a real point. Indeed, in the two isotropic coordinates the normalized generator has eigenvalues $1,-1$ and complex conjugation interchanges the two coordinates. Thus $i$ times the generator lies in the real compact Lie algebra. Exponentiating the doubled generator along the unit circle gives real points. The full rotation acts trivially in the defining representation, whose differential is faithful. Hence its adjoint action on the compact Lie algebra is trivial. It commutes with every one-parameter subgroup and therefore with the connected compact group. Since the compact realization separates regular functions, the equality of left and right translation holds on the coordinate algebra. For the connected compact groups in the proposition, [the formal proof](../AlgebraicFPP/CentralRotationQuotient.lean#L84) also treats the case in which $z$ is given initially as a complex point. [Positivity of Haar integration](../AlgebraicFPP/RealCentralInvolution.lean) implies that a central involution is real. The proof realizes the quotient by the matrix coefficients of a [finite-dimensional space of invariant functions](../AlgebraicFPP/CentralEvenCoordinates.lean) containing generators of the [invariant algebra](../AlgebraicFPP/CentralEvenAlgebra.lean). For every regular function $f$, both $f+\sigma f$ and $f\,\sigma f$ belong to that algebra. Evaluating and differentiating these identities gives the [kernel on complex points and the injectivity of the differential](../AlgebraicFPP/EvenPointKernel.lean). Surjectivity follows from the [tangent map of a dominant homomorphism](../AlgebraicFPP/TangentCover.lean).

For the spin cover in the example, the map to $\mathrm{SO}(6)\times\mathrm{SO}(3)$ is induced by the two spin projections. The product of their kernels is $\{\pm1\}^2$. Dividing by the diagonal subgroup leaves exactly $\{1,z\}$. Both spin projections are surjective with invertible differential, and the same properties hold after dividing by the diagonal subgroup. On this quotient the compact stabilizer is $\mathrm{SO}(2)\times\mathrm{SO}(4)\times\mathrm{SO}(3)$. Projection onto the last two factors has the required differential.

**Proposition.** Assume the compact Cartan, positive system, Killing norm, real adjoint action, defining representation and connectedness hypotheses of [the signature case](../AlgebraicFPP/OrthogonalDescent.lean#L30), together with the good-range and unitary summand hypotheses. For every such pair assume the following.

1. If $z=1$, the integral projected signs of §6 hold.
2. If $z\ne1$ and there is a rotation axis, the projected images of §7 hold for genuine modules.

Then the first-level assertion holds for every such pair.

**Proof.** If $z=1$, no nonzero module can be genuine. The [integral projection argument](../AlgebraicFPP/OrthogonalQuotientImages.lean) therefore suffices. If there are no rotation axes, the condition defining the common value is empty and one may take $z=1$.

Suppose $z\ne1$ and fix a rotation axis. The doubled circle takes $-1$ to $z$, so $z^2=1$. Its weights on the defining representation are twice the integral plane weights. Thus $z$ acts trivially on every column. It also acts trivially in the adjoint representation. Faithfulness of the tangent inclusion and connectedness imply centrality. The preceding lemma gives the quotient $\pi$. Consequently [both actions descend](../AlgebraicFPP/SignatureRotationBase.lean) along $\pi$. The differential identifies the two compact Lie algebras, so the descended adjoint action gives a [Cartan pair](../AlgebraicFPP/CartanRotationDescent.lean) with the original real Lie algebra and Cartan involution. The [compact weight data and doubled circles](../AlgebraicFPP/RotationQuotient.lean) descend, with the same Cartan subalgebra, positive element and norm. The image of the compact realization is connected. Injectivity of pullback preserves the absence of nontrivial idempotents downstairs. The common full rotation downstairs is $\pi(z)=1$, so the first hypothesis applies to $K_0$.

The two eigenspaces of $z$ are submodules, since the kernel is central and acts trivially on the Lie algebra. Irreducibility forces precisely one of them to be the whole module. In the $+1$ case the module descends. Lemma 10.1 preserves the first noncompact level and permits the weakly good realization to be tested on the quotient. In the $-1$ case the second hypothesis gives the [genuine first-level assertion](../AlgebraicFPP/SpinImagesAfterDescent.lean). Combining these cases by the [double-cover equivalence](../AlgebraicFPP/SpinReduction.lean) proves the proposition. $\square$

The [signature theorem](../AlgebraicFPP/OrthogonalDescent.lean) first passes to a compact cover carrying the defining action and then applies the proposition. [Theorem 1.1](../AlgebraicFPP/Paper.lean) and [Corollary 10.2](../AlgebraicFPP/ClassicalCasesCorollary102.lean) now use this implication. The two restricted image assertions remain hypotheses. The quotient is constructed in the proof. The obstruction above concerns the stronger product requirement on the cover and gives no counterexample to Theorem 1.1.

## The projection of the long operator

**Proposition.** Let $M$ and $N$ be Harish–Chandra modules. Suppose $i\colon U\to M$ and $q\colon M\to U$ are morphisms with $qi=1_U$. Put $p=iq$. For any morphism $A\colon M\to N$, the images of $Ap$ and $Ai$ are canonically isomorphic. Under this identification the quotient map to the first image equals the quotient map to the second image composed with $q$.

**Proof.** The identity $Ap=(Ai)q$ gives one inclusion of images. The identity $Ai=(Ap)i$ gives the other. The equality of quotient maps follows by composing with the inclusion into $N$, which is injective. If $Ai$ has irreducible image containing $\mu$, the same is true of $Ap$. By linear reductivity, any embedding of $\mu$ in the latter image lifts through the quotient $M\to\mathrm{im}(Ap)$. Consequently $Ap$ is nonzero on the $\mu$-isotypic subspace of $M$. See [RestrictedLongImage](../AlgebraicFPP/RestrictedLongImage.lean). $\square$

**Application to §6.** Fix the induction in stages on the face determined by the moving exponents. The [selection at the origin](../AlgebraicFPP/TemperedCompactProjection.lean) chooses a simple summand of the tempered induction whose further induction contains the given lowest type. The compact identifications preserve evaluation. Since evaluation determines compact intertwiners, the induced projection has constant compact realization $p$ along the ray. For the factorization $A_t=C_tB_t$ of the unprojected operator, the preceding proposition therefore replaces the initial factor $B_t$ by $B_tp$. The [integral identity](../AlgebraicFPP/IntegralTemperedRestriction.lean) is preserved under this composition.

The result [sorted_of_induction_in_stages](../AlgebraicFPP/IntegralImageInStages.lean) proves the sorted product assertion used by [longProduct_of_one_column](../AlgebraicFPP/OrientedSortedStandard.lean). Its hypotheses include the realization in stages, the change of order, the positive image theorem on the selected summand, and the specified compact factorization with its rank-one formulas. The proof makes no assertion of irreducibility for the image on the full induction.

## Orientation in Lemma 7.5

**Proposition.** Let $\chi$ be the determinant sign, or the sign of the product of the determinants, and let $K^+=\ker\chi$. Suppose that some $r\in K$ has order two and $\chi(r)=-1$. Let $M$ be a joint module with finite-dimensional commuting algebra for which every submodule admits an equivariant retraction. Suppose a compact type $\mu$ occurs with multiplicity one. Suppose there are involutions $T$ on $M$ and $L$ on $\mu$ intertwining the respective compact actions with their $\chi$-twists, and $T$ commutes with the Lie algebra action. Then there is a simple direct summand $U$ of $M$ containing the entire $\mu$-isotypic subspace. It is $T$-stable and admits an equivariant projection commuting with $T$. Its two orientation spaces are nonzero, irreducible and inequivalent for the Lie algebra and $K^+$.

**Proof.** The two hypotheses on the commuting algebra and retractions are those of item 13 of the catalogue. They imply a finite direct sum decomposition by [finite_sum_of_retractions](../ClassicalFPP/UnitaryPairDecomposition.lean). Multiplicity one gives a [simple summand](../AlgebraicFPP/SelectedCompactSummand.lean) containing the image of every $K$-map $\mu\to M$. For such a map $f$, the composite $TfL$ is again a $K$-map. Consequently $T$ preserves the isotypic space, which generates $U$ by simplicity. If $p$ projects onto $U$, then $(p+TpT)/2$ still has image in $U$, fixes $U$ pointwise and commutes with $T$. The two eigenspaces are exchanged by $r$. The index-two argument in [AlgebraicOrientation](../ClassicalFPP/SectionSevenAlgebraicOrientation.lean) gives irreducibility and inequivalence. See [lemma75_of_commutant](../AlgebraicFPP/TemperedCommutantOrientation.lean) and the [description by values of induced sections](../AlgebraicFPP/SelectedInducedOrientation.lean). $\square$

**Plane exchange.** Let $F$ be an intertwiner from the selected summand to another oriented module with involution $T'$. The space on which $FT=T'F$ holds is stable under the Lie algebra and $K$, since both sides transform by the same sign. Thus one nonzero vector in this space suffices. A permutation of the plane signs and an even number of sign reversals preserve their product. The [exchange lemma](../AlgebraicFPP/PlaneExchangeOrientation.lean) applies when the corresponding identity has been verified on a nonzero oriented vector. It does not require invertibility of $F$.

The selected-summand statement differs from the full irreducibility assertion used on p. 54 of the manuscript. That page invokes Vogan [V86, Theorem 17.6]. Complete reducibility by itself does not imply irreducibility. For the alternative argument requiring a type in every simple quotient, see [PlaneTemperedQuotient](../AlgebraicFPP/PlaneTemperedQuotient.lean).

## Repeated exponents in §6.2

**Proposition.** Fix the two compact rows. Suppose two sets of nonnegative line and plane exponents have the same retained spectrum. There are permutations of the lines and of the planes carrying one list of exponents to the other and preserving the degree of each plane.

**Proof.** Test the spectrum identity against functions supported at content zero to recover the nonzero line exponents with multiplicity. At positive content $c=(l-1)/2$ use functions supported at positive difference from $c$. Each plane with positive exponent contributes exactly once, through the positive member of the pair $y,-y$. The number of planes of degree $l$ and the number of lines are fixed by the compact rows. Subtraction therefore restores all zero multiplicities. The two resulting bijections are given by [RetainedSpectrum.relabel](../AlgebraicFPP/IntegralSpectrumOrder.lean). $\square$

The odd subset is pulled back by the permutation of the lines. This preserves its cardinality and all conditions in the definition of an admissible motion. Thus [OrdinarySigns.of_relabelling](../AlgebraicFPP/IntegralSpectrumOrder.lean) requires ordinary series for the relabellings of one inducing character. The spectrum alone does not determine that character.

## Orientation of the standard integral

On a basis of the signed tensor spaces indexed by $(s,j)$ with $s_i\in\{1,-1\}$, the operator $T$ acts by $\prod_i s_i$. If the individual determinant signs of an inducing group element are $t_i$, the image of the $s$-space lies in the $st$-space. Consequently $T$ intertwines the inducing action with its twist by $\prod_i t_i$. For each $\epsilon=\pm1$, the [eigenspace of $T$](../AlgebraicFPP/PlaneParitySpaces.lean) is exactly the sum of the tensor spaces with $\prod_i s_i=\epsilon$. A permutation of the planes preserves $\prod_i s_i$.

The [integral argument](../AlgebraicFPP/PlaneParityIntegral.lean) uses the determinant $+1$ of a plane permutation and the positive determinant of the real vector root group. It proves preservation of the eigenspaces at every regular point, including zero when regular there, from the signed action on the inducing spaces, the integral formula on the positive ray, meromorphic continuation and separation by evaluation. The [continuation argument](../ClassicalFPP/SectionSevenOrientationIntegral.lean) is applied to scalar matrix coefficients.

## The principal series of §7.1

Fix a motion $x(t)=x+t\mathbf 1_I$ and a positive regular grading $y$ refining the order of $x$. The [initial projection](../AlgebraicFPP/SpinInitialProjection.lean) uses only the chosen grading and the restriction of the long operator to a simple tempered summand whose induction contains the prescribed lowest type. Its compact realization is independent of $t$. The [calculation on the lowest circles](../AlgebraicFPP/SelectedSpinCircles.lean) and the [signature specialization](../AlgebraicFPP/SpinImageInStages.lean) give the compact wall identities for all the allowed types.

The [application at a regular grading](../AlgebraicFPP/SpinPrincipalProjection.lean) gives `ProjectedSpinImages` under the fine principal-series realization, the compatible chamber variations and induction in stages, the ordinary standard-operator hypotheses and, in odd–odd signature, opposition on the tempered labels. It does not assume that the unprojected long operator has simple image.

### Odd split signature

**Proposition.** Suppose the standard modules on the fixed face have the stated compact decomposition at the origin and their compact realizations are identified along the face. Suppose their positive images have the Langlands properties of §3, their labels are unique at the origin, and the Cartan twist of a standard module is isomorphic to the standard module with the transformed label whenever opposition fixes the parameter. If the prescribed compact type is lowest at the origin, these data give the opposition condition of §7.1.

**Proof.** On each summand containing the type, transport of compact occurrence to the origin gives lowestness by the split inclusion. The long image contains this type. It is a simple subquotient of the original induction, so multiplicity one identifies it with the prescribed constituent. Transport the twisted quotient map along the given isomorphism of standard modules. The twisted image is simple. Consequently the transported map and the standard projection have the same kernel, giving an isomorphism of their quotients. See [oddOpposition_of_standard_modules](../AlgebraicFPP/SpinOppositionSelection.lean). The [fixed-label argument](../ClassicalFPP/SectionSevenOpposition.lean) then uses uniqueness at the origin. $\square$

## The mixed case of §7.3

**Proposition (equal exponents).** Group the two-planes having a common **positive** exponent into general linear blocks. Leave the zero exponents in the orthogonal factor. Suppose the compact and infinitesimal actions, determinant involutions and evaluation of the two inducing coefficients have the [stated tensor product realizations](../AlgebraicFPP/PlaneGroupedCoefficient.lean). Suppose also that the full general linear products before and after grouping satisfy the irreducibility, scalar endomorphism and reflection conditions of [the unrestricted calculation](../AlgebraicFPP/PlaneFullBlock.lean). If the selected coefficient before grouping is irreducible, then the coefficient after grouping is irreducible.

**Proof.** Write $V,Y$ for the two full linear coefficients, $T,U$ for their determinant involutions and $W$ for the common residual space. A simultaneous determinant condition allows the action of a determinant-negative element on either linear factor to be coupled with an operator on $W$. Thus one cannot simply discard the determinant-negative elements. By [density and projection onto the even part](../AlgebraicFPP/PlaneOrientationDensity.lean), the determinant-positive operators suffice to test invariance under all endomorphisms preserving the eigenspaces of the involution on the linear factor. The same assertion holds for any finite collection of vectors in the tensor product.

To a stable subspace $S\subset V\otimes W$ associate the space of $z\in Y\otimes W$ satisfying $(f\otimes 1)z\in S$ for every linear $f\colon Y\to V$ with $fU=Tf$. The [reverse construction](../AlgebraicFPP/PlaneParityTransfer.lean) recovers $S$ by applying rank-one maps separately on the two eigenspaces. The determinant-negative actions exchange the eigenspaces and preserve the same residual condition in the two constructions. The image of the linear evaluation $e\colon Y\to V$ is nonzero and invariant under the full linear action, hence is all of $V$. Since $eU=Te$, a linear right inverse can be averaged with its conjugate under the two involutions. The [evaluation argument](../AlgebraicFPP/PlaneSurjectiveEvaluation.lean) therefore identifies the nonzero stable subspace over the selected simple subspace with its transfer. This proves [irreducibility](../AlgebraicFPP/PlaneGroupedCoefficient.lean). $\square$

For use with items 2 and 13 of the [catalogue](../../docs/knowledge/paper/admissions.md), one removes the common exponent **before** imposing the determinant condition. Write $l_i\geq 2$ for the plane degrees. The [imaginary cover](../AlgebraicFPP/PlaneCartanCover.lean) on the compact torus has equation $z^2=\prod_i u_i^2$. The character $z\prod_i u_i^{l_i-2}$ has angular weights $l_i-1$. The [imaginary inequalities](../AlgebraicFPP/PlaneCartanParameters.lean) are strict and there are no real roots on this Cartan of the full linear product. For such data the [full block argument](../AlgebraicFPP/PlaneTemperedBlock.lean) takes uniqueness up to isomorphism of the simple quotient, retention of a multiplicity-one lowest type, finite-dimensionality of the commuting algebra and splitting of submodules. It deduces simplicity of the induction at relative exponent zero. It does not apply the connected-group conclusion directly to a determinant subgroup.

**Proposition (deformation).** In the notation of §7.3, assume the compact realizations of the ordinary family, the lowest type and plane test, the standard operators regular on the nonnegative crossed coroots with their restriction formulas, and the inductions in stages and positive image hypotheses specified in [family_of_grouping](../AlgebraicFPP/PlaneExceptionalFamily.lean). Then the normalized operators give the exceptional deformation and the prescribed signs at the origin.

**Proof.** Put $x_i(v)=x_i+v\mathbf 1_I(i)$ for $v\geq0$. The [two fixed orders](../AlgebraicFPP/PlaneDeformationOrder.lean) and a dominant order at $v$ give a factorization through the chosen family, with all crossed parameters nonnegative. This includes simultaneous equalities. On the lowest and adjacent branches the [continued scalars](../AlgebraicFPP/PlaneHolomorphic.lean) are $1$ and $(u-c)/(u+c)$, respectively, with $c>0$ and $u$ the crossed parameter. In particular their values at $u=0$ are $1$ and $-1$. The restrictions are [identified by continuation](../AlgebraicFPP/PlaneWallRestriction.lean). The [order inequalities](../AlgebraicFPP/PlaneDeformationWalls.lean) and the degree restrictions exclude $u=c$ on the adjacent branches where injectivity is required. There is no assertion that every stationary factor is invertible. The preceding proposition permits the [positive image argument](../AlgebraicFPP/PlanePositiveStages.lean) after grouping. The [image through the intermediate order](../AlgebraicFPP/PlaneThroughImage.lean) and multiplicity one identify the selected constituent. Applying the [deformation argument](../AlgebraicFPP/PlaneGroupedDeformation.lean) proves the assertion. $\square$

The scalar continuation is proved for these branches. Regularity of the ambient normalized standard integrals on the forward region is the separate input of item 14. The factorization avoids requiring the radial limit in Proposition 14.2 of Adams, van Leeuwen, Trapa and Vogan to be an arbitrary affine deformation.

### Lowestness and ordering in the exceptional family

**Proposition.** Write the residual signature as $(2r,2s+1)$, where $r\leq s$, and put $m=s-r$. Let $l_1\geq\cdots\geq l_r$ be integers in $[2,2m+3]$. Set $a_i=l_i-1$. Suppose that the compact type
```math
U=V_{(a_1+1/2,\ldots,a_r+1/2)}\boxtimes S
```
occurs in normalized ordinary induction, where $S$ is the spin representation of the odd factor. Use the [specified compact Cartan and norm](../AlgebraicFPP/PlaneCompactCartan.lean). Assume evaluation determines compact maps, the split character is trivial on the compact inducing subgroup, and the full rotation acts trivially in the adjoint representation and by $-1$ on the inducing coefficient. Suppose the coefficient has projections onto the simultaneous positive strings of weights $l_i+2n_i$, $n_i\geq 0$, whose compact translates separate vectors. Then $U$ is a lowest compact type.

**Proof.** Let $(\lambda,\eta)$ be the highest weight of any occurring compact type. The full rotation acts by a scalar on this type. Restriction and evaluation give a nonzero compact Levi map into the inducing coefficient, so the scalar is $-1$. Thus $p_i=|\lambda_i|-1/2$ and $q_j=\eta_j-1/2$ are nonnegative integers. Some positive string projection is nonzero on the image of the compact Levi map, since the image is stable under the compact inducing subgroup. For the even orientation sum the [reversal of an even number of circles](../AlgebraicFPP/PlaneStringParity.lean) gives the required separation from separation by all the strings.

The [sum of the first $d$ paired rotations](../AlgebraicFPP/PlanePrefixDirection.lean) is weakly dominant for each $1\leq d\leq r$. The [highest-weight bound](../AlgebraicFPP/PlanePrefixNorm.lean) gives
```math
\sum_{i=1}^d l_i\leq\sum_{i=1}^d(l_i+2n_i)
\leq\sum_{i=1}^d (p_i+q_i+1).
```
For nonnegative integers $p,q,a$ with $a\leq 2m+2$ we have
```math
\begin{aligned}
p(p+1)+q(q+4m+3)-a(a+1)-2a(p+q-a)
&=(p-a)(p-a+1)+q(q+4m+3-2a)\\
&\geq 0.
\end{aligned}
```
The first product is nonnegative by integrality. If $q\geq1$, the second factor in the second product is at least $q-1$. The [supporting inequality](../AlgebraicFPP/PlaneCost.lean) therefore includes the endpoint $a=2m+2$. Apply it in each paired coordinate. The remaining odd coordinates contribute nonnegatively. After division by the positive common diagonal entry of the weight form, the difference of the squared shifted norms is bounded below by
```math
\sum_{i=1}^r \bigl(2a_i+4(r-i)\bigr)(p_i+q_i-a_i).
```
The coefficients decrease and are nonnegative. Summation by parts and the prefix inequalities show that this sum is nonnegative. The [calculation for arbitrary signed highest weights](../AlgebraicFPP/PlaneRowCost.lean) applies since the final even coordinate has zero shift. This proves [lowestness in the induced module](../AlgebraicFPP/PlaneInducedLowest.lean), in particular for [the degrees of the retained cut](../AlgebraicFPP/PlaneCutLowest.lean). $\square$

**Proposition (initial order).** Under the preceding deformation and compact restriction hypotheses, it suffices that the prescribed irreducible module containing $U$ be a subquotient of the induction in one dominant order at the initial parameter.

**Proof.** Compact reciprocity identifies the multiplicity spaces for different orders. Take a simple subquotient carrying $U$ in the order with the moving planes first. The [compact coefficient argument](../AlgebraicFPP/PlaneInitialMultiplicity.lean) proves multiplicity one in that order before any identification with the prescribed module. On the tempered summand carrying $U$, the positive long operator in the dominant order is nonzero on $U$ and factors through the change of order. Its image is therefore a subquotient of the induction with moving planes first. Uniqueness for the compact type of multiplicity one identifies the prescribed constituent with this image. The [argument at the initial parameter](../AlgebraicFPP/PlaneMovingFirst.lean) also permits different dominant refinements of ties. The [resulting family](../AlgebraicFPP/PlaneSortedOrigin.lean) has the prescribed module at the origin. $\square$

### The oriented inducing functional

**Lemma.** Let $V$ be the space of the inducing module. Suppose that $T_i$ are the doubled simultaneous rotations on $V$, and that the string projections $p_{a,n}\colon V\to W$ separate points, with $W$ finite dimensional. Write $a_i\in\{1,-1\}$, $n_i\in\mathbb N$ and $l_i\geq 2$. Assume
```math
p_{a,n}T_i=2a_i(l_i+2n_i)p_{a,n}.
```
If the family of rotations acts locally finitely, the joint eigenspace in $V^*$ with equations $fT_i=2l_i f$ is the image of $p_{1,0}^*$. If $[T_i,D]=4D$ for some $i$, then $fD=0$ for every $f$ in this eigenspace.

**Proof.** On any finite-dimensional subspace invariant under the $T_i$, separating projections embed the subspace in a finite direct sum of joint eigenspaces. Equivalently, [one can argue by minimal dimension](../AlgebraicFPP/PlaneRotationOrbit.lean), applying $T_i-2a_i(l_i+2n_i)$ to eliminate a string with a different eigenvalue. Thus a joint eigenfunctional annihilates the common kernel of the matching projections. Only $(1,0)$ matches the indicated eigenvalues. [Duality](../AlgebraicFPP/PlaneRotationDual.lean) gives the first assertion. The functional $fD$ would have eigenvalue $2l_i-4$, which lies strictly between $-2l_i$ and $2l_i$. This proves the second assertion. $\square$

**Application.** [Detection on the highest compact line](../AlgebraicFPP/PlaneRotationSpectrum.lean) makes this finite-dimensional space nonzero. In a diagonal basis, a root acting on the inducing representation has both matrix indices in one split eigenspace. For the order placing the positive angular eigenline first, [comparison of the diagonal entries](../AlgebraicFPP/PlaneRootOrientation.lean) gives either zero angular weight or an increase of four in one doubled rotation. Hence the finite-dimensional space is stable under the dual action of the Borel. A [maximal real eigenvalue argument](../AlgebraicFPP/PlaneExtremal.lean) gives a simultaneous Cartan eigenfunctional annihilating the positive root spaces. [The character calculation](../AlgebraicFPP/PlaneInducingCharacter.lean) needs the real infinitesimal character of one prescribed subquotient at the origin. The proof allows any Cartan for this original character.

The [family theorem from the oriented strings](../AlgebraicFPP/PlaneOrientedFamily.lean) uses this argument, the [common compact differential](../AlgebraicFPP/PlaneRotationDifferential.lean), the [oriented lowest-type calculation](../AlgebraicFPP/PlaneOrientedLowest.lean) and the [multiplicity calculation before selection](../AlgebraicFPP/PlaneSingleMultiplicity.lean). Its hypotheses still include the realization of the strings and compact rows, an initial ordinary subquotient, the compatible Cartan and the restrictions and factorizations of the associated operators. [Passage to the series](../AlgebraicFPP/PlaneFamilySeries.lean) is available both on the whole group and on a retained factor with the prescribed correspondence.

### Restriction of the grouped induction

Let $H$ be the compact group of the product of full general linear blocks, $K$ the compact group of its plane Levi and $j:K\to H$ the inclusion. Write $\psi:H\to\{\pm1\}$ for the product of determinants, $\chi=\psi\circ j$, and $H^+=\ker\psi$. Suppose that $r\in K$ satisfies $r^2=1$ and $\chi(r)=-1$. Let $(V,\rho)$ be the plane coefficient, $(Y,\sigma)$ its normalized induction and $e:Y\to V$ evaluation at the identity. Let $W$ denote the residual representation. The residual compact group $I$ has component character $\theta$.

**Lemma.** Suppose that the angular coefficient has the [discrete plane tensor realization](../ClassicalFPP/OrdinaryDiscretePlaneTensor.lean) with positive circle degrees and that the determinant character restricts to the product of the plane determinants. Then there are involutions $T$ on $V$ and $U$ on $Y$ intertwining the respective determinant twists and satisfying $eU=Te$.

**Proof.** On the tensor of signed discrete strings, $T$ multiplies a vector of signs $(s_i)$ by $\prod_i s_i$. The [compact action on the strings](../AlgebraicFPP/PlaneDiscreteOrientation.lean) gives $T\rho(k)=\chi(k)\rho(k)T$. The infinitesimal action preserves the sign of each string. By the [evaluation adjunction](../AlgebraicFPP/PlaneOrientationInduction.lean), $Te$ lifts uniquely to an intertwiner into the determinant twist. Applying the involution twice induces $T^2e=e$, so uniqueness gives $U^2=1$. The proof for [normalized induction](../AlgebraicFPP/PlaneLinearDeterminant.lean) includes the modular character. $\square$

**Lemma.** Let $(F,\gamma)$ be a finite-dimensional compact test representation of $H$. Suppose evaluation on $Y$ satisfies compact Frobenius reciprocity for $F$. Every $\ker\chi$-map $f:F\to V$ lifts to an $H^+$-map $F\to Y$.

**Proof.** Put $f^r=\rho(r)f\gamma(jr)$. Both $a=f+f^r$ and $b=T(f-f^r)$ are $K$-maps, since $\ker\chi$ is normal and $T$ anticommutes with $\rho(r)$. If $A,B$ are their respective lifts, $(A+UB)/2$ is the desired lift. This is [positive_extension](../AlgebraicFPP/PlaneEvenFrobenius.lean). The [tensor version](../AlgebraicFPP/PlaneTensorExtension.lean) follows by writing the image of a basis of $F$ in finitely many coordinates of $W$. No finiteness of $W$ is needed. $\square$

**Proposition.** Suppose the compact group of the grouped Levi maps onto
```math
\{(h,b)\in H\times I:\psi(h)=\theta(b)\},
```
the positive linear subgroup lifts as a closed reductive subgroup, and the small compact action and the parabolic projections agree under this map. Suppose also that the two ordinary parabolics satisfy the compact spanning and intersection conditions. Given a compatible embedding of the small inducing representation into $V\otimes W$, its induction admits an equivariant injection into $Y\otimes W$ respecting evaluation.

**Proof.** Apply the [finite restriction theorem](../AlgebraicFPP/CompactRestrictionQuotient.lean) on the lifted positive linear subgroup and the preceding lemma. The values at translates by $H^+$ determine a vector of $Y$, since any missing component is reached by $jr$. Thus the finite lifts agree on overlaps. The [compact square](../AlgebraicFPP/PlaneCompactSquare.lean) gives equivariance for each pair of equal signs, including pairs of negative signs. The [block projection](../AlgebraicFPP/PlaneBlockDensity.lean) identifies the kernels of the two parabolic projections and intertwines their adjoint actions. Equality of the half-traces follows. The [evaluation identity on the parabolic](../AlgebraicFPP/PlaneTensorStages.lean) therefore agrees with the tensor action. Differentiating on the compact subgroup and using the sum of the two Lie algebras gives [equivariance on the full Lie algebra](../AlgebraicFPP/PlaneEvaluationDifferential.lean). $\square$

**Corollary.** Under these hypotheses, suppose the small representation is simple, the full linear inducing representation is simple and admissible, and the full product has the classification and unitary commutant properties of items 2 and 13. For circle degrees $k_i\geq 2$, normalized induction at zero in the grouped Levi is simple.

**Proof.** The [angular parameter](../AlgebraicFPP/PlaneCartanCover.lean) is regular for the imaginary roots of the full product. The classification gives a unique simple quotient up to isomorphism and a common compact type of multiplicity one. The commuting algebra is finite dimensional and all subrepresentations split. Hence the [full linear induction is simple](../AlgebraicFPP/PlaneTemperedBlock.lean). For the restriction, [evaluation is onto](../AlgebraicFPP/PlaneEvaluationOnto.lean) because the compact restriction of coordinate rings is surjective. The preceding proposition and the [paired actions](../AlgebraicFPP/PlanePairedInduction.lean) give the [comparison of the two coefficients](../AlgebraicFPP/PlaneInducedGrouping.lean). The [transfer of invariant subspaces](../AlgebraicFPP/PlaneGroupedCoefficient.lean) proves the assertion. This is [mixed_parity_induction](../AlgebraicFPP/PlaneMixedInduction.lean). $\square$

This argument permits a nontrivial action of the other component on the residual representation. It does not infer simplicity on a subgroup from simplicity on the full group alone. In the application one must still exhibit the group maps, the block projection and the small tensor embedding in the preceding proposition.

### The parabolics on the deformation ray

Let $I$ be the set of moving indices of §7.3 and let $y_i(t)=x_i+t\mathbf 1_I(i)$ for $t\geq 0$. For $z\in\mathbb R^r$ let $H(z)$ be real and in the $-1$ eigenspace of the Cartan involution. Suppose a faithful matrix realization intertwines the compact adjoint action with conjugation and has a fixed simultaneous decomposition for $H(z)$ with eigenvalues $0,z_1,-z_1,\ldots,z_r,-z_r$. Suppose the coordinate elements $H(e_i)$ are nonzero, mutually orthogonal and of common Killing length squared $n$. For a regular signed order $a$ write $a^0(x)$ for the element obtained by setting $a_i=0$ whenever $x_i=0$. Write $\mathfrak q(z)$ for the sum of the nonnegative eigenspaces of $\mathrm{ad}\,H(z)$.

**Proposition.** Choose the fixed order $a$ of the moving and stationary indices, and let $d$ be an order sorting $y(t)$ that preserves $a$ on equal entries. In the normalized induction for $d$ the relative induction on the zero block can be taken independently of $t$ and $d$. On its centralizer one may next group the equal positive entries. The second relative parabolic is
```math
\mathfrak q(d^0(y(t)))\cap\mathfrak z_{\mathfrak g}(H(y(t))).
```
The relative character at this step is trivial. The outer character has differential $c\,n^{-1}B(H(y(t)),-)$, where $B$ is the Killing form and $c$ is the normalization in the split coordinates. Both comparisons preserve evaluation. The second comparison holds for every summand of the induction at zero.

**Proof.** An index with zero exponent is stationary. The [partition of the simultaneous eigenspaces](../AlgebraicFPP/PlaneFaceOrder.lean) for $a^0(x)$ therefore equals the corresponding partition for $d^0(y(t))$. On the zero block sorting preserves the original order. Outside this block the only equalities in the first partition are identities. The matrix entries show that the two inner parabolics coincide, including their projections. A matrix commuting with $H(a^0(x))$ preserves each part of the partition. Hence the equality of centralizers holds also for the [compact stabilizers](../AlgebraicFPP/PlaneCoarseFlags.lean), without an assumption of connectedness.

A strict inequality between weights of $H(y(t))$ remains strict for $H(d^0(y(t)))$. The corresponding [parabolic inclusions and projections](../AlgebraicFPP/PlaneCollectFlags.lean) give the stated relative parabolic. The [relative trace](../AlgebraicFPP/PlaneInnerTrace.lean) is the trace on its positive subspace. The [split projection](../AlgebraicFPP/PlaneStationaryInduction.lean) gives the asserted differential, which extends to the outer parabolic by [Killing orthogonality](../AlgebraicFPP/PlaneCoarseCharacter.lean). Thus the difference of the two differentials on the finer parabolic vanishes. The compact characters are trivial. Applying [induction in stages with evaluation](../AlgebraicFPP/PlaneFlagRefinement.lean) proves the [first comparison](../AlgebraicFPP/PlaneStationaryStage.lean) and the [second comparison](../AlgebraicFPP/PlaneOrderedBlocks.lean). For the decomposition into simple summands the first comparison uses the finite dimensionality of the commuting algebra and the existence of invariant complements. $\square$

### Split axes and crossed coroots

Choose a real orthonormal frame on each compact row. Pair disjoint sets of the same positive size on the two rows. For the $i$th set let $H_i$ be the sum of the symmetric off-diagonal matrices exchanging the matched vectors. Put $H(z)=\sum_i z_iH_i$. A line has one matched pair, a plane has two. Assume the signature action, the signature Cartan involution and connectedness of the compact group.

**Proposition.** These axes satisfy the simultaneous decomposition above. Write $B$ for the Killing form and $n=B(H_i,H_i)$ for the common squared length. Suppose $\beta$ is a nonzero weight of the simultaneous adjoint action. Write $\beta_i=\beta(e_i)$ and $q=\sum_i\beta_i^2$. For any $k>0$, the character with differential $kn^{-1}B(H(z),-)$ takes the value
```math
\frac{2k}{q}\,\beta(z)
```
on the coroot. In particular, each forward crossing in the signed order has nonnegative crossed parameter. The parameter vanishes precisely on the corresponding wall.

**Proof.** The [defining representation](../AlgebraicFPP/PlaneSignatureAction.lean) intertwines the compact action with conjugation. For each matched pair the sum and difference of the two vectors give the eigenspaces with opposite eigenvalues. The remaining vectors give eigenvalue zero. The resulting [simultaneous projections](../AlgebraicFPP/PlaneSignatureDecomposition.lean) are independent of the parameter. Flipping a single vector negates the corresponding elementary exchange and fixes the others. Permutations of matched pairs identify their squared lengths. [Invariance of the Killing form](../AlgebraicFPP/PlaneKillingSum.lean) therefore gives orthogonality and equality of the squared lengths.

A nonzero matrix entry of a joint eigenvector identifies $\beta$ with the [difference of two weights](../AlgebraicFPP/PlaneActualRoot.lean) in the defining representation. By orthogonality its [coroot](../AlgebraicFPP/PlaneActualCoroot.lean) is $H(2\beta_i/q)$. The [Killing pairing](../AlgebraicFPP/PlaneKillingCoroot.lean) gives the displayed formula. The [signed order](../AlgebraicFPP/PlaneForwardCharacter.lean) gives $\beta(z)\geq 0$ at a forward crossing, and $2k/q>0$. This proves the assertion. $\square$

Thus the [regularity test](../AlgebraicFPP/PlaneRegularCone.lean) need only be applied to roots which actually occur. Analytic regularity on the closed cone and dependence on the crossed parameters are the external input of item 14.

**Proposition.** The evaluation-preserving isomorphism for the two successive inductions is natural in the coefficient. If the comparison between two orders commutes with all endomorphisms of the common zero-exponent coefficient, it restricts to every direct summand. If the long operator factors on the full coefficient through the positive integral and an isomorphism on the target, and the positive integral commutes with the inclusion of a summand, the restricted long operator factors through the positive integral on that summand followed by an injection.

**Proof.** Both composites in the naturality square have the same evaluation, by the two counit identities. [Uniqueness in Frobenius reciprocity](../AlgebraicFPP/PlaneStagedNaturality.lean) gives equality. For inclusion $i$ and retraction $p$, commute the comparison with the [projector](../AlgebraicFPP/PlaneNaturalStages.lean) $ip$. Apply the preceding naturality square to $i$ and commute the positive integral past the induced inclusion. The [resulting map on the target](../AlgebraicFPP/PlaneLongStages.lean) has left inverse given by the inverse isomorphism followed by induction of $p$. $\square$

### The four-dimensional exchange in Lemma 7.4

**Proposition.** Suppose $L=l_i\geq k=l_t\geq 2$. Let $\phi$ be evaluation at the identity on the intermediate ordinary induction with real exchange parameter $y\geq0$. Assume the two discrete-series strings have absolute weights $L+2n$ and $k+2m$, where $n,m\geq0$. Retain the other circle weights in (17). Assume the standard operator is injective at zero and does not kill a highest vector of a least compact type for $y>0$. For either order of the two planes, a vector of the tested compact type in the kernel with nonzero evaluation forces
```math
L\leq l_j,\qquad 2y=L-k+2 .
```
In particular there is no such vector at a moving crossing in the complementary product or in the sorting product.

**Proof.** Choose oriented isotropic coordinates on the two planes and index the basis by $0,1,2,3$. Write $E_{ij}$ for the matrix units. Put
```math
X=E_{03}-E_{21},\quad Y=E_{30}-E_{12},\quad
U=E_{02}-E_{31},\quad V=E_{20}-E_{13}.
```
Take a simultaneous weight vector $v$ detected by evaluation and orient the circles so that the weights are positive. The compact weight bound and the parity of the two strings give weight $(L,k)$, $Xv=0$ and $U^2v=0$. The same bound gives $L\leq l_j$ if $Uv\ne0$. The norm comparison in `exchange_lowest` gives $w=Uv\ne0$ and $\phi(Vw)=b\phi(v)$, where $a=L+k$ and $b=L-k+2$, since $bv-Vw$ is highest of weight $(L,k)$.

Set $M=\mathrm{diag}(1,1,-1,-1)$, $P=E_{13}+E_{20}$, $N=E_{03}+E_{21}$, $R=E_{02}+E_{31}$, $Q=2E_{23}$ and $Z=2E_{01}$. The grading is $\sigma M$ for $\sigma=\pm1$. Its nilradical is a single $2$-by-$2$ block with eigenvalue $2$, so its half-trace is $4$. The vector
```math
b(b-1)(aP+QY)w-(b-1)(aM+2NY)Vw-(aR-ZY)V^2w
```
is highest of weight $(L,k)$ and lies in the kernel. Its evaluation is
```math
\sigma a(b-1)(b-2y)\phi(Vw).
```
Indeed $Yw$ and $YV^2w$ evaluate to zero by the two lower bounds on absolute weights. This proves $b=2y$. In a sorting inversion the fixed degree exceeds the moving degree, which is at least $l_j$. At a complementary crossing the strict inequality from (16) excludes $2y=b$ whenever $L\leq l_j$. $\square$

`PlaneExchange.evaluation_kernel` proves the resulting vanishing for a compact map into the kernel. The hypotheses specify a four-dimensional placement, compatibility of the rotations, the ordinary character on the grading element and the lowest-type action. The calculation of the nilradical and both signs of the normalized evaluation are internal to the proof.

## The reverse transition at the short end of Lemma 7.4

The proof in [PlaneEndDetection](../AlgebraicFPP/PlaneEndDetection.lean) uses the action on the kernel of a local intertwiner. Write $k=l_i$ and let $2b+1$ be the dimension of the odd row of the local end. Let $E$ be the rotation sending the first even axis to the second and let $K_{ac}$ denote the corresponding rotation on two odd axes. Fix $\theta^2=-1$. Write $M_a,N_a$ for the noncompact elementary matrices joining the two even axes respectively to the odd axis $a$. Set $L_a=M_a-\theta N_a$. The grading element is $H=M_i+N_j$, where $i,j$ here label the two paired odd axes.

**Lemma.** Suppose that evaluation $\varphi$ annihilates the positive root spaces acting on the induced module and that $\varphi(Hw)=(2x+2b)\varphi(w)$. Suppose that $p$ is a map from the spin representation into the kernel, intertwining the odd rotations and having even weight $k+1/2$ in the orientation $\theta$. Write $c_a$ for Clifford multiplication with $c_a^2=-1$. For $s$ satisfying $(c_i-\theta c_j)s=0$, one has
```math
\varphi\left(\sum_a L_a p(c_a c_i s)\right)=(k-2x)\varphi(p(s)).
```

**Proof.** The element $M_j-N_i+E-K_{ij}$ has degree two. The elements $M_a-K_{ia}$ and $N_a-K_{ja}$ have degree one for $a\ne i,j$. Evaluation therefore gives
```math
\begin{aligned}
\varphi(L_i w)+\theta\varphi(L_j w)&=(2x+2b)\varphi(w)-\theta\varphi(Ew)+\theta\varphi(K_{ij}w),\\
\varphi(L_a w)&=\varphi(K_{ia}w)-\theta\varphi(K_{ja}w).
\end{aligned}
```
The calculation in [PlaneEndThreshold](../AlgebraicFPP/PlaneEndThreshold.lean) substitutes $K_{ac}p=p\,c_a c_c/2$ for distinct indices and $Ep=-\theta(k+1/2)p$. The $2b-1$ remaining coordinates contribute equally. Summing gives the formula. $\square$

The contracted map $s\mapsto\sum_a L_a p(c_a s)$ has weight $k-1/2$, intertwines the odd rotations and has image in the same kernel. If $2\le k\le 2b+1$, the shifted norm estimate and retention of the least spin row force this map to vanish. When $x>k/2$ the formula excludes a nonzero adjacent coefficient. The argument applies to both signs of $\theta$. [PlaneEndKernel](../AlgebraicFPP/PlaneEndKernel.lean) selects a nonzero pure tensor if a nonzero evaluation exists, and eliminates both possible weights of its even component.

[PlaneFlagComparisons](../AlgebraicFPP/PlaneFlagComparisons.lean) requires invertibility on the trial compact multiplicity spaces only at changes of order with different slopes. Its hypotheses are injectivity at those exchanges and ends, together with the indicated ordinary induction data. It does not require invertibility of the whole induced operator. The local applications still require the placements of the matrices in the actual Levi groups, their character and compact action formulas, and the lowest-type normalizations.

## The orthogonal half-density and the compact norm on the whole intermediate Levi

**Lemma.** Suppose that the short-end Levi is the centralizer of the coarse grading and has one active four-dimensional space and $2b-1$ unpaired axes. The differential of the half-density at the end grading is $2b$.

**Proof.** On the defining representation the end grading has two eigenvalues $1$, two eigenvalues $-1$ and $2b-1$ further zero eigenvalues in the zero space of the coarse grading. The map $X\mapsto B(-,X-)$ for the defining symmetric form $B$ identifies the orthogonal Lie algebra with the alternating forms. The degree of an alternating coordinate is the negative sum of the two eigenvalues. Only coordinates of coarse degree zero contribute. The positive degrees consist of one $2$ and $2(2b-1)$ copies of $1$. Their half-sum is $2b$. The computation is in [PlaneOrthogonalDensity](../AlgebraicFPP/PlaneOrthogonalDensity.lean). The brackets of the grading with the two compact rows give the noncompact matrices used in the preceding lemma by [PlaneEndGeneration](../AlgebraicFPP/PlaneEndGeneration.lean). $\square$

**Lemma.** Let $J$ be the ordinary induced module of an irreducible coefficient $D$ at a wall. Assume that compact translates separate evaluations. Let $\mathfrak s$ be the sum of the unchanged plane factors in the inducing Levi. Suppose that the remaining summands centralize $\mathfrak s$, the compact action normalizes $\mathfrak s$ and preserves its rotations up to signs, and each translated evaluation lifts the actions of $\mathfrak s$ from the unchanged factors of the intermediate Levi. Assume these factors commute with the active compact block. If the kernel of an intertwiner contains an active highest vector, it contains one of the same active weight with lowest absolute degrees on all the unchanged planes, provided those degrees occur on $D$. The same assertion holds for a nonzero map from the odd spin representation with prescribed even weight.

**Proof.** Choose a compact translate on which evaluation of the vector is nonzero. The image of the invariant subspace under this evaluation is stable under $\mathfrak s$. The sum of its translates by the commuting Lie algebra and the normalizing compact action exhausts $D$ by irreducibility. A nonzero linear functional of the desired rotation character therefore restricts, after one of these translations, to a nonzero functional on the image. It has the prescribed character up to signs. The translations and the change of signs are treated in [PlaneOtherFactors](../AlgebraicFPP/PlaneOtherFactors.lean) and [PlaneOtherEvaluation](../AlgebraicFPP/PlaneOtherEvaluation.lean).

On a finite-dimensional rotation-stable space with this one-dimensional quotient, take a subspace of least dimension admitting such a quotient. Subtract the prescribed scalar from a rotation. If the resulting operator does not vanish, its image is contained in the kernel of the quotient. If the quotient is nonzero on its kernel, that kernel is a smaller such space. Otherwise the quotient factors through the image, again giving a smaller space. Both are stable under every rotation by commutativity. See [PlaneRotationCharacter](../AlgebraicFPP/PlaneRotationCharacter.lean). For a finite-dimensional spin source the same argument applies to the space of linear maps by postcomposition. This proves the assertion. $\square$

[PlaneAngularBottom](../AlgebraicFPP/PlaneAngularBottom.lean) obtains the required character on $D$ from a nonzero trial coefficient. For the two-plane exchange the compact norm includes $(s+2)^2+t^2$ together with the sum of the squares of the unchanged degrees. For the end it includes $q^2$ and the shifted odd norm. If the first odd coordinate is $a+1/2$, the latter exceeds the shifted spin norm by at least $a(4b-1+a)$. [PlaneExchangeRoot](../AlgebraicFPP/PlaneExchangeRoot.lean) and [PlaneEndRoot](../AlgebraicFPP/PlaneEndRoot.lean) now use the lowest-type normalization on the full intermediate Levi. They still require the specified compact and Lie coordinates, the inducing strings, and the action of the normalized operator at the lowest types. The exchange uses a compatible embedding for each orientation.

## The two local comparisons in the original orthogonal coordinates

Write $H_i$ for the split matrix on the two paired axes indexed by $i$, $C_i$ for the sum of their two infinitesimal rotations, and $H(y)=\sum_i y_i H_i$. Say that $i$ is isolated if $y_i\ne0$ and $|y_i|\ne |y_j|$ for $j\ne i$.

**Lemma.** In the centralizer of $H(y)$ the summands belonging to isolated indices are ideals. The full compact stabilizer preserves each of their rotation lines and acts on each by a sign.

**Proof.** The matrix $H_i$ is the spectral function of $H(y)$ given by $x\mapsto x/y_i$ on $|x|=|y_i|$ and zero elsewhere. Thus every element commuting with $H(y)$ commutes with $H_i$. For a set $U$ of isolated indices the idempotent $P=\sum_{i\in U}H_i^2$ commutes with the centralizer. Multiplication by $P$ maps this Lie algebra to the centralizer of every fine grading on the same axes. Its image and kernel commute. This gives the decomposition and the required lifts through the relative parabolic in [PlaneOtherSeparation](../AlgebraicFPP/PlaneOtherSeparation.lean).

In the defining space of a single isolated summand, restriction to one of the two nonzero eigenspaces identifies the compact Lie algebra with the skew matrices of size two. Hence the conjugate of $C_i$ is a scalar multiple of $C_i$. Its square remains $-H_i^2\ne0$, so this scalar is $1$ or $-1$. The argument in [PlaneCircleSigns](../AlgebraicFPP/PlaneCircleSigns.lean) does not require connectedness. $\square$

**Lemma.** Suppose that the level $|t|>0$ contains exactly $i,k$. The corresponding orthogonal summand admits the four-dimensional general linear Lie algebra in either orientation, with the prescribed signed split grading.

**Proof.** Let $Q$ be the matrix of the symmetric form. Let $A$ have as columns the sums of paired basis vectors with the second member multiplied by $y_i/t$ or $y_k/t$ as appropriate. Put $B=A^{\mathsf T}/2$. Then $BA=1$, $A^{\mathsf T}QA=BQB^{\mathsf T}=0$. The required embedding before passage to the circle eigenbasis is
```math
X\longmapsto AXB-Q(AXB)^{\mathsf T}Q.
```
The two terms have zero products in both orders. Restriction by $Y\mapsto BYA$ recovers $X$, and the orthogonal relation determines the action on the opposite eigenspace. The separate circle eigenbases give both signs of each rotation in [PlaneExchangeCoordinates](../AlgebraicFPP/PlaneExchangeCoordinates.lean). $\square$

[PlaneSignatureCentralizers](../AlgebraicFPP/PlaneSignatureCentralizers.lean), [PlaneLeviCoordinates](../AlgebraicFPP/PlaneLeviCoordinates.lean) and [PlaneTangentCircles](../AlgebraicFPP/PlaneTangentCircles.lean) identify these coordinates and rotations for the actual signature in either order. [PlaneExchangeAtWall](../AlgebraicFPP/PlaneExchangeAtWall.lean) and [PlaneEndAtWall](../AlgebraicFPP/PlaneEndAtWall.lean) apply the two comparisons to such a centralizer. These two implications require the relative induction with the stated character, its inducing strings, compact weights of the trial type, and the action on the lowest types. They do not assume a direct-product splitting of the compact stabilizer.

## Adjacent chambers and the two parameters in stages

For a signed index $p$ write $w_p(x)=\pm x_i$, and let $e_p$ be the corresponding signed coordinate vector. Put $H(x)=\sum_i x_iH_i$. Let $B$ be the Killing form, with $B(H_i,H_j)=n\delta_{ij}$ and $n\ne0$. The plane character on the fine parabolic has differential $2B(H(x),-)/n$.

**Proposition.** Suppose two adjacent regular gradings exchange $p$ and $q$, with $p$ preceding $q$ in the first grading. Suppose that the fine flags have a common inducing Levi, the specified plane characters and trivial compact character. Under the hypotheses of [PlaneAtCommonWall](../AlgebraicFPP/PlaneAtCommonWall.lean) both normalized inductions admit a common outer parabolic and a common outer character. In the intermediate Levi the two gradings are opposite.

**Proof.** All reversed pairs give the same oriented linear form by [PlaneSignedWallEquation](../AlgebraicFPP/PlaneSignedWallEquation.lean). A positive linear combination of the gradings at which the reversed pair ties therefore preserves every strict inequality common to the two orders. Let $z$ denote this singular grading. Within the centralizer of $H(z)$ the relative order is given by any $d$ with $w_p(d)<w_q(d)$. This identifies the parabolic, the radical and the compact inclusion in [PlaneWallSubalgebra](../AlgebraicFPP/PlaneWallSubalgebra.lean) and [PlaneWallGrading](../AlgebraicFPP/PlaneWallGrading.lean).

For distinct underlying indices put $d=e_q-e_p$, $u=w_q(x)-w_p(x)$ and $y=x-ud/2$. At an end put $d=e_i$, $u=x_i$ and $y=x-ud$. Then $w_p(y)=w_q(y)$, so $H(y)$ is central in the intermediate Levi and fixed by the compact stabilizer. The quotient of the fine character by the character of $y$ descends through the fine projection. Its pullback to the relative parabolic has differential
```math
\frac{2}{n} B(H(x)-H(y),-).
```
The normalized evaluation maps compose by [PlaneWallStages](../AlgebraicFPP/PlaneWallStages.lean) and [PlaneWallCharacters](../AlgebraicFPP/PlaneWallCharacters.lean). The values on $H(d)$ and $-H(d)$ are $2u$ and $-2u$, respectively, by [PlaneWallHeights](../AlgebraicFPP/PlaneWallHeights.lean). $\square$

**Lemma.** Let $S$ be a set of integral rotation weights. Suppose a finite-dimensional compact representation occurs in the intermediate induction, is spanned by simultaneous rotation eigenvectors and has all its integral rotation weights in $S$. If the discrete coefficient has the indicated string decomposition, some weight in $S$ occurs on that coefficient.

**Proof.** A nonzero compact map has nonzero composite with evaluation by compact covariance and separation. Some joint eigenvector has nonzero image. Projection of this image to a nonzero string component identifies the eigenvalues with integral string degrees. See [PlaneCompactSpectrum](../AlgebraicFPP/PlaneCompactSpectrum.lean). $\square$

[PlaneSpectrumMinimum](../AlgebraicFPP/PlaneSpectrumMinimum.lean) applies this lemma to the two compact norm tests. [PlaneWallExchange](../AlgebraicFPP/PlaneWallExchange.lean) and [PlaneWallEnd](../AlgebraicFPP/PlaneWallEnd.lean) give the local kernel conclusions under the lowest-type normalization of [PlaneLeadingActions](../AlgebraicFPP/PlaneLeadingActions.lean) and, at parameter zero, injectivity of the unitary comparison. [PlaneRotationLifts](../AlgebraicFPP/PlaneRotationLifts.lean) and [PlaneRestrictedTrial](../AlgebraicFPP/PlaneRestrictedTrial.lean) use the same ambient compact tensor action at every such wall. Existence of the ambient tensor description and identification of the standard integral with the induced local comparison are separate requirements.

## The relative standard operators on the moving ray

**Proposition.** In the notation of [PlaneMotionComparisons](../AlgebraicFPP/PlaneMotionComparisons.lean), let $x(v)=x+v1_I$ for $v\geq 0$. Suppose that the normalized operators satisfy the stated regularity on nonnegative crossed coroots and the restriction in stages of [PlaneStandardInStages](../AlgebraicFPP/PlaneStandardInStages.lean). For the latter restriction take unitary comparison at zero and assume that the relative lowest types occur once and survive in the positive Langlands image. Under the discrete string and compact tensor hypotheses of that proposition, the exchange and end comparisons hold on the entire ray.

**Proof.** The two relative inducing characters have the same differential on the common intermediate Cartan and opposite grading elements, by [PlaneWallOpposition](../AlgebraicFPP/PlaneWallOpposition.lean). The intermediate parameter at an exchange is $u/2$ on the normal vector and at an end is $u$ on its coordinate vector. The hypotheses at zero therefore concern precisely the unitary comparisons.

For positive $u$, let $v_0$ be a nonzero vector in the kernel of the relative operator satisfying the minimal weight test. A compact projection to a simple summand detects $v_0$. Composing this projection with a compact section gives an endomorphism of the source. The weight test for its value on $v_0$ therefore identifies a type of multiplicity one retained by the image. Write $f$ for the surjection to the image, $g$ for a compact section and $q$ for the detecting projection. The maps $q$ and $qgf$ agree on the lift by $g$ of the retained type. Multiplicity one and complete reducibility give $q=qgf$, contradicting $qv_0\ne0$. The precise projection and multiplicity argument is in [PlaneRetainsTypes](../AlgebraicFPP/PlaneRetainsTypes.lean), with the two specializations in [PlaneExchangeMinimumImage](../AlgebraicFPP/PlaneExchangeMinimumImage.lean) and [PlaneEndMinimumImage](../AlgebraicFPP/PlaneEndMinimumImage.lean).

[PlaneIntegralComparisons](../AlgebraicFPP/PlaneIntegralComparisons.lean) applies this argument after restriction to each wall. [PlaneMotionComparisons](../AlgebraicFPP/PlaneMotionComparisons.lean) uses the closed coroot inequalities, so coincident parameters require no choice of limiting order. [PlaneSplitDirection](../AlgebraicFPP/PlaneSplitDirection.lean) verifies reality and vanishing on the compact algebra of the differential in the direction of motion. $\square$

The occurrences in the Langlands image and the analytic statements in this proposition are explicit hypotheses. Application of the listed external results requires the corresponding identifications of the inducing representations and of the normalized operators.

## The restriction to a tempered summand

Let $x(v)$ be the exceptional deformation and let $d$ be a dominant order at $v$. Separate the zero coordinates of $x(v)$ first and group the equal positive coordinates afterwards. The first induction at relative parameter zero is independent of $v$. The second has as its target Levi the centralizer of $H(x(v))$.

**Lemma.** Suppose that all nonzero entries of $x(v)$ are distinct. Every irreducible summand of the first zero induction remains irreducible under the second induction at zero.

**Proof.** The signed eigenspaces of the grading after the first step are precisely those of $H(x(v))$. Indeed, two signed coordinates are equal only if they have identical indices and signs or if both are zero. The compact stabilizers therefore coincide, including their components, by [PlaneEqualStabilizers](../AlgebraicFPP/PlaneEqualStabilizers.lean). The relative parabolic projection is surjective by the two projection identities in stages. Evaluation is surjective by compact reciprocity. Its kernel is zero since every compact translate of a vector in the kernel has zero evaluation. Under this bijection the Lie action differs from the given one by a scalar functional, which leaves invariant subspaces unchanged. This proves the assertion by [PlaneSameCompact](../AlgebraicFPP/PlaneSameCompact.lean) and [PlaneStationarySimple](../AlgebraicFPP/PlaneStationarySimple.lean). $\square$

**Proposition.** Assume the full linear and residual product identifications of [PlaneCoupledBlocks](../AlgebraicFPP/PlaneCoupledBlocks.lean) for the equal positive blocks, including the stated hypotheses on the full linear induction. Then the second induction is irreducible on the selected simple summands for all $v\geq0$. If a moving coordinate $i$ and a fixed coordinate $j$ coincide, their degrees satisfy $\ell_i+2<\ell_j$.

**Proof.** In the absence of a positive coincidence use the lemma. Otherwise enumerate the positive coordinates, keeping their actual exponents as block labels. Each degree is at least two. The mixed-parity assertion of [PlaneMixedInduction](../AlgebraicFPP/PlaneMixedInduction.lean) applies with the residual action and yields [PlanePositiveBlocks](../AlgebraicFPP/PlanePositiveBlocks.lean). The degree inequality follows from
```math
(\ell_i-\ell_j+2)/2 < x_i+v-x_j = 0.
```
See [PlanePositiveCollision](../AlgebraicFPP/PlanePositiveCollision.lean). $\square$

The comparison of the sorted induction with its realization in stages preserves evaluation at the identity by [PlaneSortedEvaluation](../AlgebraicFPP/PlaneSortedEvaluation.lean). Naturality and a split inclusion of a summand give both the commutative square for the partial sort and an injective map on the target of the positive long operator. [PlaneOrderedIntegrals](../AlgebraicFPP/PlaneOrderedIntegrals.lean) and [PlaneRayRestriction](../AlgebraicFPP/PlaneRayRestriction.lean) give the two comparisons simultaneously. The positivity condition concerns precisely the roots outside the grouped Levi.

Finally [PlaneMixedRay](../AlgebraicFPP/PlaneMixedRay.lean) combines these results with the wall comparisons. The theorem `exceptional_on_ray` in [PlaneMixedFamily](../AlgebraicFPP/PlaneMixedFamily.lean) deduces the family and residual signs for the specified module at the origin. Its assumptions include the compact tensor and string data, an initial dominant ordinary subquotient, the positive-block identifications, the Hermitian criterion and the stated hypotheses on standard integrals. It does not by itself construct the inducing representations of an arbitrary retained factor.

## The linear factor and the double cover

Let $E$ and $T$ be orthonormal frames in the two opposite definite rows. The frame $E+T$ spans the sum of the positive eigenspaces. For a matrix $D$ in this frame, write $\iota(D)$ for its action on this sum and the negative transpose action on the dual sum, extended by zero.

**Proposition.** The relative parabolic for the positive blocks is the direct sum of the linear parabolic and the complementary orthogonal ideal. Its half-density differential is the pullback of the linear half-density differential. A compact matrix stabilizing the positive and negative sums acts by the same orthogonal matrix $M$ on $E$ and $T$. Its simultaneous extension by the identity on the remaining space has determinant $\det M$ in each row.

**Proof.** The positive projector is $(\iota(1)^2+\iota(1))/2$. Restriction to its image splits the centralizer, with section $\iota$. Restricting the positive and nonnegative adjoint eigenspaces to a commuting centralizer preserves their spectral decompositions. The complementary ideal has degree zero, so the two nilradicals have the same adjoint trace. This gives [the relative block projection](../AlgebraicFPP/PlaneCollectedGrading.lean). The signature involution exchanges the positive sum and its dual, up to the row sign. Adding and subtracting the two action identities gives [the common matrix on the two rows](../AlgebraicFPP/PlaneCompactDiagonal.lean). In the first row its extension is $1+E(M-1)E^t$. The identity $\det(1+AB)=\det(1+BA)$ gives the required determinant, and the [second calculation](../AlgebraicFPP/PlaneRowDeterminant.lean) uses $T$ in place of $E$. $\square$

**Lemma.** Let $G$ be a connected linearly reductive complex algebraic group with the real presentation used for compact factors. Let $H$ be a linearly reductive algebraic subgroup with Lie algebra $\mathfrak h$. Suppose that $\mathfrak g=\mathfrak h+[\mathfrak g,D]$ for some $D\in\mathfrak h$. A homomorphism $f$ of $G$ into an affine algebraic group is a closed immersion if its differential is injective and its restriction to $H$ is a closed immersion.

**Proof.** A regular class function vanishing on $H$ vanishes on $G$. Indeed, its derivatives at the identity define a cyclic functional on $U(\mathfrak g)$. In each degree its symmetrization gives an invariant homogeneous polynomial vanishing on $\mathfrak h$. The assumed tangent space equality and [restriction to a regular section](../AlgebraicFPP/RegularSection.lean) imply vanishing on $\mathfrak g$. Induction in the enveloping algebra filtration and connectedness give the [class function assertion](../AlgebraicFPP/PlaneRegularTorus.lean).

Let $p\in\ker f$. Injectivity of the differential implies $\mathrm{Ad}(p)=1$. Thus $p$ acts by a scalar $z$ on each irreducible $G$-module $V$. The closed immersion on $H$ gives a finite-dimensional representation $W$ of the target with a nonzero $H$-map $W\to V$. On $\mathrm{Hom}(W,V)$ the function $\det(1-g)$ vanishes on $H$ and hence on $G$. At $p$ it is $(1-z)^{\dim\,\mathrm{Hom}(W,V)}$, so $z=1$. The [irreducible modules separate points](../AlgebraicFPP/PlaneDetectKernel.lean).

The kernel remains trivial over every complex algebra by reducedness of the kernel in characteristic zero. Comparing the two maps into the tensor square of the rational function field over the field of pullbacks identifies these fields. A common denominator exists on every finite-dimensional translation module. Translate it so its value at the identity is $1$. The antipode [removes this denominator](../AlgebraicFPP/PlaneRemoveDenominator.lean), proving surjectivity on coordinate rings. This proves [the lemma](../AlgebraicFPP/PlaneRegularImmersion.lean). $\square$

Application to a given spin Levi still requires identification of the diagonal subgroup and its period lattice. The two determinant formulas alone do not determine the action of the kernel of a covering.

## The simultaneous special orthogonal subgroup

Keep the preceding notation. Suppose that the defining compact representation has differential given by the inclusion in the orthogonal Lie algebra in the prescribed real coordinates. Suppose that the compact torus has the common half-turn of §7 and that each paired infinitesimal rotation in the two rows is the sum of the corresponding toral directions.

**Proposition.** Let $E,T$ consist of the two coordinate columns of each plane in any list of $n$ such pairs. The simultaneous action of $\mathrm{SO}(2n,\mathbb C)$ on the two frames, trivial on their orthogonal complement, lifts to a connected algebraic subgroup of the complexified compact group. Its defining action on $E$ identifies its complex points bijectively with $\mathrm{SO}(2n,\mathbb C)$, and the matrix coefficients of this action generate its coordinate algebra.

**Proof.** For a skew matrix $Y$, write $s(Y)=EYE^t+TYT^t$. Consider the subgroup generated by the real tangent vectors of this form. Its algebraic closure has precisely the prescribed complex tangent algebra. Indeed, commuting with $EE^t$ and $TE^t$ and annihilating $1-s(1)$ characterize the simultaneous tangent action among skew matrices. These [linear identities persist](../AlgebraicFPP/PlanePairedSubgroup.lean) under passage to the algebraic closure. The opposite inclusion follows from stability under [complex conjugation](../AlgebraicFPP/PlaneRealRows.lean). The two frames therefore carry [the same representation](../AlgebraicFPP/PlaneRowsAction.lean).

The product of the two half-turns of a pair is the identity. Consequently the simultaneous torus factors through squaring in each coordinate, and [its differential](../AlgebraicFPP/PlanePairedRotation.lean) has the undoubled integral periods. For the regularity criterion above choose a block diagonal skew matrix $D$ with distinct nonzero squares on the planes. An off-diagonal skew matrix is $[B,D^2]$ for a symmetric $B$, by division by the differences of these squares. Since $[B,D^2]=[BD+DB,D]$, the toral directions and the adjoint orbit span [the tangent algebra](../AlgebraicFPP/PlaneRegularPaired.lean). The weights on the defining space contain both signs of each coordinate. The preceding criterion proves [surjectivity on coordinate rings](../AlgebraicFPP/PlaneDiagonalFaithful.lean).

Connectedness and skew symmetry give orthogonality and determinant one. For the reverse inclusion, the exponential of each [coordinate rotation](../AlgebraicFPP/PlaneRotatePoint.lean) occurs in the representation. These rotations [generate the special orthogonal group](../AlgebraicFPP/PlaneRotationGeneration.lean). In reducing a column of norm one, two nonzero entries with nonzero sum of squares can always be chosen if there are at least two nonzero entries. Indeed, with at least three entries, vanishing of all pairwise sums of squares would force the three squares to vanish. With exactly two, their sum is one. This proves [the assertion on complex points](../AlgebraicFPP/PlaneSpecialGroup.lean) and hence [the lift](../AlgebraicFPP/PlaneSpinLift.lean). $\square$

The determinant condition for the subgroup preserving the positive blocks concerns the **product** of their determinants. It does not require a separate choice of positive determinant in each block.

### Invariant subspaces in the positive blocks

Let $H$ be the product of the orthogonal groups on the blocks of equal positive exponents, let $\psi$ be the product of the determinants, and put $H^+=\ker\psi$. Let $J$ be the compact centralizer of the exponents. All assertions on points in this paragraph refer to complex points. The [projection to the positive blocks](../AlgebraicFPP/PlanePositiveQuotient.lean) gives a homomorphism $p:J\to H$. The simultaneous copy of $H^+$ is normal in $J$. Write $q:J\to I$ for the quotient by this copy. Then $j\mapsto(p(j),q(j))$ identifies $J$ with the pairs $(h,b)$ satisfying $\psi(h)=\theta(b)$, where $\theta$ is the character induced by $\psi p$. The kernel of $\psi$ has [the full compact Lie algebra](../AlgebraicFPP/PlaneDiagonalTangent.lean). Indeed, if a regular function $x$ vanishes on $H^+$, then $(1+\psi)x=0$. Differentiation at the identity gives $2\,dx=0$.

**Proposition.** Let $S$ be the normalized induction at relative parameter zero for the full product of general linear groups and let $Z$ denote its discrete inducing coefficient. Suppose that $S$ is irreducible with scalar endomorphisms, and let $e:S\to Z$ be its surjective evaluation map. Suppose that the orientation involutions of $S$ and $Z$ intertwine $e$, that both signs occur in $Z$, and that the reflection acts as in [the full group criterion](../AlgebraicFPP/PlaneParitySimple.lean). For any complex vector space $W$, a subspace $B\subset S\otimes W$ invariant under the linear Lie algebra and $H^+$ is determined by $(e\otimes 1)B$.

**Proof.** The density theorem and symmetrization by the reflection show that $B$ is stable under every endomorphism of $S$ preserving the orientation eigenspaces. Average a linear section of $e$ with its conjugate by the two involutions to obtain an orientation-preserving section $a$. Suppose that $(e\otimes1)B\subset(e\otimes1)B'$. For any orientation-preserving maps $u:S\to Z$ and $v:Z\to S$, the map $au$ preserves $B$ after tensoring with the identity. Thus $(u\otimes1)B\subset(e\otimes1)B'$. Since $ve$ preserves $B'$ in the same sense, $(vu\otimes1)B\subset B'$. Applying this assertion to finite sums of rank-one maps on the two eigenspaces gives $B\subset B'$. The [formal proof](../AlgebraicFPP/PlaneEvaluatedSubspace.lean) uses only finitely many coordinates for each tensor. $\square$

**Application to Lemma 7.5.** For a simple small coefficient $X$, the image under evaluation of a nonzero invariant subspace of its relative induction is all of $X$. Under the [diagonal inclusions](../AlgebraicFPP/PlaneDiagonalStage.lean) it suffices to embed $X$ into $Z\otimes W$ for the small linear Lie algebra and its determinant-one compact subgroup. [Compact Frobenius reciprocity](../AlgebraicFPP/PlaneDiagonalExtension.lean) extends this embedding to the induced modules. The [half-density identity](../AlgebraicFPP/PlaneDiagonalEvaluation.lean) and [compact differential](../AlgebraicFPP/PlanePositiveDifferential.lean) establish equivariance for the full linear Lie algebra. The proposition then proves irreducibility. In [the discrete series formulation](../AlgebraicFPP/PlaneDiagonalInduction.lean) the positive-block classification and commuting-algebra assumptions concern only the full linear groups. The inclusion and the small coefficient embedding are explicit hypotheses of this formulation.

## Restriction of the original inducing coefficient

Write $x_i(v)=x_i+v\,1_I(i)$ for the deformation parameter and put $P_+=\{i:x_i>0\}$. The moving coordinates are strictly positive at the origin, so $P_+$ is unchanged along the ray. Fix an ordering of the planes. Let $M$ be the fine Levi and let $M_0$ be obtained by grouping the zero coordinates. The grading defining $M_0$ agrees with the fine grading on $P_+$ and vanishes on its complement. Let $Z_0$ be the original coefficient of $M$ and let $Z$ be the tensor of the positive discrete planes on the full linear group.

**Proposition.** Suppose that $Z_0$ embeds in $Z\otimes U$ for the small linear Lie algebra and the [simultaneous compact lift](../AlgebraicFPP/PlaneRestrictedCoefficient.lean) of the determinant-one subgroup. Here $U$ is a complex vector space with trivial action of these groups. Then every simple summand of the zero induction from $M$ to $M_0$ admits the coefficient embedding of the preceding proposition, with a possibly larger multiplicity space.

**Proof.** Write $p$ for the given embedding and $e$ for evaluation at the identity. For a point $c$ of the compact group of $M_0$, choose a point $k(c)$ of the small full linear compact group with the same action on the positive blocks. Such a point exists by [the block projection](../AlgebraicFPP/PlaneRelativeOrbit.lean). Map a vector $v$ of the summand to the function
```math
c\longmapsto (k(c)^{-1}\otimes1)p(e(c v)).
```
The translates of $v$ span a finite-dimensional space. The same holds for the linear compact translates of the finitely many coefficients in $Z$. Thus this function belongs to the algebraic tensor product of $Z$ with the vector space of $U$-valued functions. Compact translates of evaluation separate vectors. The simultaneous subgroup acts through the fine Levi, and the [half-density differential vanishes](../AlgebraicFPP/PlaneStationaryTrace.lean) on the positive linear Lie algebra, since this algebra commutes with the nilradical of the zero induction. These facts give [both intertwining identities](../AlgebraicFPP/PlaneStationaryCoefficient.lean). $\square$

**Corollary.** With the orthogonal and torus data of [the simultaneous lift](../AlgebraicFPP/PlaneSignedLift.lean), assume the [full linear data](../AlgebraicFPP/PlaneFullLinearBlocks.lean) at each coincidence of positive exponents. Relative induction from $M_0$ to the centralizer of $x(v)$ is irreducible on each simple summand under consideration for every $v\ge0$.

**Proof.** Apply the proposition and the diagonal induction argument at a positive coincidence. In the absence of a coincidence the earlier evaluation isomorphism applies. This proves [the corollary](../AlgebraicFPP/PlaneSimpleAtCollision.lean). $\square$

In [the resulting deformation theorem](../AlgebraicFPP/PlaneMixedFamily.lean) no separate tensor description of a summand of the zero induction is required. The input on the positive planes is a restriction of the original coefficient and the full linear data, including the classification and commuting-algebra statements. The theorem still requires the initial ordinary subquotient, the compact and discrete-series realizations, and the stated conditions on the normalized integrals.

## Orientation and the higher strings

Write $S$ for the split grading element of a regular plane flag and $\mathfrak m=\ker\,\mathrm{ad}\,S$. Let $K_i$ be $2\sqrt{-1}$ times the simultaneous infinitesimal rotation of the two signed copies of the $i$th plane.

**Lemma.** There is a Cartan subalgebra stable under the compact adjoint containing $S$ and every $K_i$. The eigenvalues of $\mathrm{ad}\,K_i$ on $\mathfrak m$ belong to $\{0,4,-4\}$. One can choose the positive roots first by $S$, then by $\sum_i K_i$, so that the positive root spaces contained in the inducing parabolic either act trivially on the coefficient, commute with all the $K_i$, or have weight $4$ for at least one $K_i$.

**Proof.** The [signed frames](../AlgebraicFPP/PlaneMixedFrame.lean) and [rotation identity](../AlgebraicFPP/PlaneMixedMatrix.lean) give commuting elements fixed by the compact adjoint. A maximal commuting real subspace of self-adjoint elements has self-normalizing complex span, by self-adjointness of their adjoint actions. This gives the [Cartan subalgebra](../AlgebraicFPP/PlaneAdjointCartan.lean). For $D_i=K_i/2$, one has $D_i^3=D_i$. The projection $D_i^2$ is the square of the $i$th split block and commutes with $\mathfrak m$ by regularity of the flag. A nonzero weight for $K_i$ thus arises only between the two nonzero eigenspaces of $D_i$. This proves the [eigenvalue assertion](../AlgebraicFPP/PlaneRotationEigen.lean). Choose a [successive refinement](../AlgebraicFPP/PlaneSuccessiveChamber.lean) of the two orderings. A root of positive $S$-degree acts trivially because the split grading acts by zero on the untwisted coefficient. For degree zero the sum of the rotation weights is nonnegative. The [conclusion](../AlgebraicFPP/PlaneOrientedCartan.lean) follows. $\square$

**Proposition.** Let $Z$ be a simple inducing module equipped with the separating signed string projections of [the inducing fibre](../AlgebraicFPP/PlaneFibre.lean). Suppose that the prescribed bottom compact type occurs in the induction and that the compact row and spin identifications hold. Then the compact translates of the all-positive string projections separate $Z$.

**Proof.** The weights on string $(a,n)$ are $2a_i(l_i+2n_i)$, with $a_i=\pm1$ and $n_i\ge0$. Since $l_i\ge2$, changing sign in a coordinate costs at least eight in absolute weight difference. Let $U$ be the common kernel of the positive projections. A joint root vector of $\mathfrak m$ changes each coordinate by at most four. Composing a positive projection with its action and then with a scalar functional therefore gives a joint eigenfunctional which vanishes on $U$. Here one works on each finite-dimensional compact orbit span and uses separation by the projections, as in [the joint kernel argument](../AlgebraicFPP/PlanePositiveKernel.lean). Such root vectors and the zero weight space span the Levi, so $U$ is stable under $\mathfrak m$.

By compact reciprocity and [the extremal coefficient calculation](../AlgebraicFPP/PlaneRotationSpectrum.lean), the projection at $(1,0)$ is nonzero. Hence $U\ne Z$. The intersection of all compact translates of $U$ is stable under both actions by equivariance. Simplicity makes this intersection zero. This proves [the assertion](../AlgebraicFPP/PlanePositiveOrbit.lean), including the case of a disconnected compact stabilizer. $\square$

The [central character](../AlgebraicFPP/PlaneCoefficientGrade.lean) is also determined. The bottom spin coordinate $1/2$ forces the half-turn to act by $-1$. The half-turn lifts to the compact stabilizer and remains central there. A nonzero compact map into $Z$ obtained by evaluation produces a negative eigenvector. Its eigenspace is invariant under both actions, hence is all of $Z$.

These arguments dispense with a separate even-orientation assertion on the higher strings. The compact fibre identities on the extremal row and the identification of the original discrete-series blocks are still required.

**Lemma.** The discrete coefficient described by the string projections has finite compact multiplicities.

**Proof.** Fix a finite-dimensional compact representation $E$. For each string, evaluation on its projection sends a compact morphism from $E$ into $Z$ to a linear map from $E$ to the finite-dimensional residual spin representation. A nonzero such map is a simultaneous eigenvector for precomposition by the rotation operators on $E$. Each of these operators has finite spectrum, and the tuple of signed string weights determines the string. Thus only finitely many of the evaluations are nonzero. They separate the morphisms since the projections separate $Z$. This proves [admissibility](../AlgebraicFPP/PlaneFibreAdmissible.lean). $\square$

## The cut in Lemma 7.3 and the origin of the deformation

Let $\alpha,\beta$ denote the two nonincreasing integral rows after subtraction of the spin weights. Write $a,b$ for their lengths, $s$ for the number of zero entries of $\beta$, and $r$ for the length of the terminal segment of $\alpha$ selected by Lemma 7.3. Write $c_i$ for the positive contents in the signed compact coordinates, and $\lambda_a$ for the projected weight. Assume the separation of the retained sites in Lemma 7.3.

**Lemma.** If some site lies outside the retained segment, there is a proper $\theta$-stable parabolic containing the parabolic of $\lambda_a$ whose zero coordinates are exactly the last $r$ and the last $s$ coordinates in the respective rows.

**Proof.** For $t>0$ put $f(t)=t$ if $t$ is strictly greater than every retained content, and put $f(t)=0$ otherwise. Extend $f$ by oddness. Separation implies that $f(c_i)=0$ exactly at the retained sites. Since $f$ is nondecreasing and odd, the simultaneous replacement of $c_i$ by $f(c_i)$ preserves every weak inequality associated to a restricted root. At least one coordinate remains nonzero. The [coarsened grading](../AlgebraicFPP/PlaneCutParabolic.lean) gives the required parabolic. $\square$

**Proposition.** Let $X$ be an irreducible Harish-Chandra module of real infinitesimal character with the given lowest type. Let $\psi$ be the parameter of the selected fine constituent with the radical shift restored. In the proper case, on the covering product for the coarser Levi $L$, the [selected inducing representation](../AlgebraicFPP/PlaneChosenFactor.lean) has a simple factor $Y$ of signature $(2r,2s+1)$. Its compact highest weight is given by the retained rows, including the original signs. Its infinitesimal character is given by the restriction of $\psi$ to the retained axes. In particular, the radical of the coarser parabolic contributes no shift on this factor.

**Proof.** The [projection comparison](../AlgebraicFPP/PlaneProjectionBetween.lean) identifies the two fine parameters. Choose the representative given by the selected fine parameter on the intermediate parabolic. The [product decomposition](../AlgebraicFPP/PlaneRetainedSummand.lean) and [restriction of the weight](../AlgebraicFPP/PlaneTailWeight.lean) now apply. The second retained row is zero before adding its spin weight. The first is the terminal segment of $\alpha$. This gives the asserted weights. Let $\mathfrak u_L$ be the radical of the coarser parabolic. The parameter on the Levi is $\psi-\rho(\mathfrak u_L)$. On its Cartan subalgebra $\rho(\mathfrak u_L)$ is half the trace of the action of the Levi on $\mathfrak u_L$. This character [vanishes on the semisimple factor](../AlgebraicFPP/PlaneFactorShift.lean), since the factor is equal to its derived algebra. The [matrix inclusion](../AlgebraicFPP/PlaneTailAxes.lean) identifies each retained axis, with zero projection on the complementary summand. These axes span the Cartan subalgebra in mixed signature. Independence of the positive system on this Cartan subalgebra gives [the equality in signed coordinates](../AlgebraicFPP/PlaneFullParameter.lean) and [the asserted central character](../AlgebraicFPP/PlaneChosenCharacter.lean). $\square$

**Corollary.** Suppose the parameter selected on the full group satisfies the paired-coordinate condition of Lemma 7.3, with nonnegative exponents $x_i$. For the same $Y$, the signed entries of a representative on its full Cartan subalgebra have real parts
$
\gamma_i+x_i,\quad \gamma_i-x_i\quad(1\leq i\leq r),\qquad 1,\ldots,s-r,
\qquad \gamma_i=(l_i-1)/2.
$
Here $l_i$ is one half more than the $i$-th entry of the first retained highest weight in the oriented coordinates.

**Proof.** The [parameter of the selected factor](../AlgebraicFPP/PlaneChosenEntries.lean) has the original signed entries on the retained axes by the proposition. The retained axes form precisely the union of the retained content blocks. Compose the given ordering of the paired coordinates with the inverse of the bijection to this union. The [resulting ordering](../AlgebraicFPP/PlaneParameterOrder.lean) preserves both the content and the signed value at each occurrence, including repetitions. $\square$

**Proposition.** Suppose the ordinary inducing data and the integral identities in [the initial induction and its operators](../AlgebraicFPP/PlaneActualCoefficient.lean) hold in the signed plane coordinates. Assume the Hermitian criterion of Theorem 2.4. Then the exceptional family can be chosen with $J(0)=Y$, and the change of compact weights is the prescribed change in the original coordinates.

**Proof.** Use the [matrix frame](../AlgebraicFPP/PlaneActualFrame.lean) to identify the split directions and rotations. For the [two chamber orders](../AlgebraicFPP/PlaneActualOrder.lean) the stationary block is kept fixed. The preceding wall and orientation arguments give [the family on the signed planes](../AlgebraicFPP/PlaneSignatureFamily.lean), with the prescribed irreducible subquotient at the origin. In the proper case, the [projection onto the retained factor](../AlgebraicFPP/PlaneTailSeries.lean) pulls back the difference of the two highest weights to the original row. When no site is removed, the [two weight restrictions are the identity](../AlgebraicFPP/PlaneEntireCut.lean), so [the same conclusion holds on the whole group](../AlgebraicFPP/PlaneWholeSeries.lean). $\square$

This gives [the reduction of the genuine image assertion](../AlgebraicFPP/PlaneGenuine.lean) in the branch in which all contents are positive. The last proposition assumes the occurrence at the origin, the identification of the discrete coefficient and its compact strings, and the applicable normalized integral identities. It does not establish those assumptions from the catalogue.

### Lowest types and the odd spin factor in Lemma 7.3

**Proposition.** In the proper mixed case of positive retained contents, take the inducing constituent prescribed by Theorem 2.3 at the cut. The retained factor is genuine, contains the indicated lowest type, and has the signed infinitesimal character prescribed by the retained entries, in the coordinates of any compatible Cartan.

**Proof.** In the comparison of the norms of the shifted highest weights, keep the exterior factor fixed. The [orthogonal coordinate calculation](../AlgebraicFPP/PlaneFactorNorm.lean) cancels its contribution. The two remaining quadratic forms differ by a positive scalar. The [product comparison](../AlgebraicFPP/PlaneFactorComparison.lean) and [minimality in the selected constituent](../AlgebraicFPP/PlaneSelectedMinimum.lean) therefore imply minimality in the retained factor. The [identification of the spin rows](../AlgebraicFPP/PlaneSpinMinimum.lean) and the restriction of the infinitesimal character give the [joint assertion](../AlgebraicFPP/PlaneRetainedParameter.lean). $\square$

**Lemma.** Suppose the odd compact factor has rank $b>0$, and the first coordinate of a highest weight on this factor is $1/2$. On any subspace invariant under the odd rotations, these rotations act by the quadratic products of Clifford generators, with the normalization of §7.

**Proof.** The [negative roots](../AlgebraicFPP/PlaneOddRoots.lean) give first coordinates in $1/2-\mathbb N$. The [short-root reflection](../AlgebraicFPP/PlaneOddAxis.lean) negates this coordinate, leaving only $\pm 1/2$. Hence [twice the infinitesimal rotation has square $-1$](../AlgebraicFPP/PlaneOddHighest.lean). The [rotation brackets](../AlgebraicFPP/PlaneRotationBracket.lean) imply the corresponding square and anticommutation relations at the remaining axes. The [volume element](../AlgebraicFPP/PlaneOddClifford.lean) supplies the last generator in odd dimension. [Restriction to the invariant subspace](../AlgebraicFPP/PlaneOddAction.lean) gives the assertion. $\square$

### The compact tensor factors of the two types in Lemma 7.3

**Lemma.** Let $M$ be the space of a compact type with the indicated highest weight in the mixed case of Lemma 7.3, either before or after the increase at $j$. Let $u$ be a nonzero highest weight vector. Denote by $A$ and $B$ the unital subalgebras of $\mathrm{End}_{\mathbb C}(M)$ generated by the infinitesimal rotations in the even and odd factors respectively. Then the map
```math
 Au\otimes Bu\longrightarrow M,\qquad au\otimes bu\longmapsto ab u
```
is an isomorphism. In the signed coordinates the even factor satisfies the weight bounds of type $D$, and the odd factor carries the required Clifford action.

**Proof.** The [two algebras commute and act jointly irreducibly](../AlgebraicFPP/PlaneBlockGenerators.lean). This gives well-definedness and surjectivity. On $Au$ the highest weight line is the [joint eigenspace](../AlgebraicFPP/PlaneCompactEigenline.lean) of the highest weight for the even Cartan. A [polynomial in its commuting operators](../AlgebraicFPP/PlaneRowProjection.lean) projects onto this line. Write $P$ for the corresponding element of $A$. If $v\in Au$ is nonzero, then $PAv\ne 0$, since otherwise $P$ annihilates $BAv$ and hence $M$. Applying these functionals to the first factor proves [injectivity](../AlgebraicFPP/PlaneRowIsomorphism.lean). The [signed weight bounds](../AlgebraicFPP/PlaneEvenDiagram.lean) and the odd rotation lemma above give the [two compact factors](../AlgebraicFPP/PlaneActualFactors.lean). The [specialization at the cut](../AlgebraicFPP/PlaneCutAngular.lean) supplies the angular data of the raised type whenever that type has the prescribed highest weight. $\square$

## The short root and the leading coefficient in §7.2

**Lemma.** Write $e_i$ and $f_j$ for the oriented Cartan coordinates of the even and odd rows. Let $i$ be a moving coordinate and let $j$ be its partner. Write $\zeta$ for the real infinitesimal displacement, normalized to take the value $2$ on each moving axis. For every nonzero vector $z$ of weight $e_i$ in the complexified Lie algebra, there is a negative compact root vector $Y$ such that $\zeta([Y,z])\ne0$.

**Proof.** The compact Cartan has [full rank](../AlgebraicFPP/PlaneShortVisibility.lean), so the [root space is a line](../AlgebraicFPP/PlaneVisibleLine.lean). Let $Z$ be the split axis of the pair. Bracketing $Z$ with the compact root of weight $f_j$ supported on the unpaired column gives a vector $\omega$ of weight $e_i$. For the opposite compact root vector $Y$, the [matrix identities](../AlgebraicFPP/PlaneShortBracket.lean) give $[Y,\omega]+\overline{[Y,\omega]}=2Z$. Thus $\mathrm{Re}\,\zeta([Y,\omega])=2$. In particular $\omega\ne0$. The [oriented coordinates](../AlgebraicFPP/PlaneShortCoordinates.lean) leave the odd row unchanged, so $-f_j$ is negative. The assertion follows by linearity. $\square$

For the compact type of highest weight $\mu$, let $\varphi$ denote projection onto its [highest line](../AlgebraicFPP/PlaneTopFunctional.lean) in a fixed coordinate. A highest tensor of weight $\mu+e_i$ has [nonzero coefficient](../AlgebraicFPP/PlaneTensorTop.lean) under $\varphi\otimes 1$. Applying the negative root vector in the lemma gives the [required nonzero projection](../AlgebraicFPP/PlaneLeadingDetection.lean). The [initial coefficient lemma](../AlgebraicFPP/PlaneFirstCoefficient.lean) identifies $\varphi$ on each nonzero copy under the indicated restrictions on the inducing representation.

## The residual spin representation in §7.2

**Proposition.** Let the two compact factors have dimensions $2r$ and $2b+1$, with $r\le b$. Write $l_i\ge 2$ for the plane degrees. Suppose the selected compact type has highest weights $(l_i-1/2)_i$ in oriented coordinates on the even factor and $(1/2,\ldots,1/2)$ on the odd factor. Let $Z$ be an inducing representation whose simultaneous circle coefficients satisfy [the weight, reversal and residual action conditions](../AlgebraicFPP/PlaneCircleStrings.lean) with irreducible residual space $R$ of dimension $2^{b-r}$. Every nonzero compact intertwiner from the selected type to $Z$ induces an isomorphism from the polarized spin space to $R$.

**Proof.** The [two cyclic spaces](../AlgebraicFPP/PlaneCutAngular.lean) generated by the highest line give the two tensor factors. The [connected compact group](../AlgebraicFPP/PlanePointFactors.lean) preserves this tensor product action. Each of the $r$ paired planes selects the $+1/2$ eigenspace of the spin circle. The odd spin representation has [dimension $2^b$](../AlgebraicFPP/PlaneSpinorSize.lean). The Clifford generators interchange the two eigenspaces for each paired plane independently. Consequently their specified joint eigenspace has dimension $2^{b-r}$.

The [highest coefficient](../AlgebraicFPP/PlaneSourceLeading.lean) of the intertwiner is nonzero by separation of the circle coefficients and the simultaneous even reversals. The action centralizing the circles [preserves the joint eigenspace](../AlgebraicFPP/PlanePolarizedAction.lean). The image in $R$ is therefore invariant, hence equals $R$ by irreducibility. Equality of dimensions gives the [isomorphism](../AlgebraicFPP/PlanePolarizedIdentification.lean). $\square$

For the actual compact type, [the identification of the circle generators](../AlgebraicFPP/PlaneSourceAngular.lean) uses twice the sum of the two paired Cartan directions. A copy of this type in a subquotient of the ordinary series at the origin yields [a nonzero compact intertwiner](../AlgebraicFPP/PlaneOriginCopy.lean) by compact reciprocity. The [construction of the deformation](../AlgebraicFPP/PlaneCutDiscrete.lean) still requires the inducing representation, the occurrence at the origin and the specified normalized integral identities.

## Restriction of the discrete tensor in Lemma 7.5

**Proposition.** For $i=1,\ldots,r$ let $D_{l_i}$ be the two-component plane representation with circle weights $\pm(l_i+2a)$ for $a\geq 0$, where $l_i\geq 2$. Suppose that the inducing coefficient $Z$ admits the [equivariant inclusion](../AlgebraicFPP/PlaneDiscreteProduct.lean) into $\bigotimes_i D_{l_i}\otimes R$ on the planes and on the commuting residual group. Here $R$ is irreducible of dimension $2^{b-r}$. The split differential of $Z$ vanishes. The coefficient satisfies the simultaneous circle conditions used above. For each subset of planes the restriction to the connected simultaneous lift embeds into a tensor of the selected discrete planes with a multiplicity space on which this lift acts trivially.

**Proof.** On the $i$-th plane the split direction acts through its traceless part, which is zero. The [circle actions](../AlgebraicFPP/PlaneTensorRotation.lean) are diagonal on the displayed tensor basis. [Even sets of reversals](../AlgebraicFPP/PlaneReverseLift.lean) lift to the stabilizer. Their [action on the extremal coefficients](../AlgebraicFPP/PlaneTensorReversal.lean) is invertible, giving the [simultaneous circle conditions](../AlgebraicFPP/PlaneSpinProduct.lean).

Let $j$ enumerate a subset of the planes. The [map on basis indices](../AlgebraicFPP/PlaneSublistTensor.lean) separating the coordinates on $\mathrm{im}\,j$ from those on its complement is injective. On the omitted planes the extended [Lie algebra element](../AlgebraicFPP/PlaneSublistLie.lean) is zero and the extended [compact element](../AlgebraicFPP/PlaneSublistCompact.lean) is the identity. The calculation in the isotropic basis includes the reflections. The [connected lift](../AlgebraicFPP/PlaneListSpecial.lean) on the subset belongs to the simultaneous lift on the full list, by inclusion of tangent images. Composing with the original inclusion gives the [required intertwiner](../AlgebraicFPP/PlaneSublistInclusion.lean). $\square$

For the [application to positive collisions](../AlgebraicFPP/PlaneDiscreteBlocks.lean) the subset consists of all indices with positive real exponent. This subset is constant on the ray. The [comparison series](../AlgebraicFPP/PlaneFullLinearSeries.lean) use the full real general linear groups attached to fibres of equal exponent. The classification and commuting algebra inputs in this formulation concern those full groups. [The deduction for the deformation](../AlgebraicFPP/PlaneOrdinaryProduct.lean) requires the discrete tensor realization, occurrence of the given module in the series at the origin and the normalized integral hypotheses.

## Regularity and the two relative images in Lemma 7.4

**Definition.** For a pair of parabolics with the same split Levi, a restricted root is crossed if it is positive for the first parabolic and negative for the second. Write $C(P,P')$ for the set of complex linear forms $\eta$ on the split Cartan such that $\mathrm{Re}\,\eta(\beta^\vee)\geq 0$ for each crossed root $\beta$.

**Proposition.** Suppose that the normalized associated integrals have the properties of [entries 2, 13 and 14](../../docs/knowledge/paper/admissions.md) in the [specified orthogonal coordinates](../AlgebraicFPP/PlaneAssociatedFacts.lean). Suppose also that the [full linear inductions](../AlgebraicFPP/PlaneFullLinearSeries.lean) are given. For the planes and the moving set $I$ of Lemma 7.3, an [ordinary realization at the initial parameter](../AlgebraicFPP/PlaneOrdinaryStart.lean) suffices for the induction and deformation hypotheses of Lemma 7.4.

**Proof.** On the real ray use the linear form
```math
\eta_v=2\sum_i(x_i+v\,1_I(i))e_i^*.
```
For a crossed root $\beta$ its evaluation on $\beta^\vee$ is the real number $4\beta(x+v1_I)/\|\beta\|^2$. Thus equality of the real evaluations gives equality of the complex evaluations. The [restriction to the line](../AlgebraicFPP/PlaneRegularIntegrals.lean) preserves the compact comparison at fixed crossed parameters and the domain includes zero. In particular this argument uses the [closed cone of associated integrals](../AlgebraicFPP/PlaneClosedIntegrals.lean) and does not require an assertion of affine regularity in the radial deformation theorem.

For a plane exchange the compact roots of the active factor are $e_i\pm e_j$. If $p\geq |q|$ is the dominant pair, its contribution to the shifted squared norm is $(p+2)^2+q^2$. In the last factor the contribution from the odd orthogonal group of rank $b$ is $\|\lambda+2\rho_{B_b}\|^2$. The spin representation has all highest coordinates equal to $1/2$. The remaining circles contribute their squared characters. The [exchange](../AlgebraicFPP/PlaneExchangeLength.lean) and [last factor](../AlgebraicFPP/PlaneLastLengths.lean) arguments pass from a compact vector to its projection on a simple compact summand. The [rank-one image comparison](../AlgebraicFPP/PlanePositiveWall.lean) uses invertibility at zero and multiplicity one with survival of the lowest types at positive parameter.

For a split inclusion $i\colon V\to Z$ with retraction $p$, naturality of a comparison $B$ with respect to $ip$ gives
```math
B\,F(i)=W(i)\bigl(W(p) B\,F(i)\bigr).
```
This gives [restriction to the summand](../AlgebraicFPP/PlaneIntegralSummand.lean) and [factorization in stages](../AlgebraicFPP/PlaneOrderedNaturality.lean) for the grouped operator. The [initial series theorem](../AlgebraicFPP/PlaneInitialSeries.lean) follows upon applying the restriction of the discrete tensor proved above. $\square$

The existence of the associated integrals and the Langlands image assertions are external hypotheses of this proposition. The identification of the initial series is a separate question.

## The mixed case of Lemma 7.3

**Proposition.** Assume the four results on ordinary induction and Hermitian modules specified in [PlaneInductionTheorems](../AlgebraicFPP/PlaneSignatureFromProjection.lean). In the genuine case with no zero content, every exceptional interval of Lemma 7.3 admits the required family of standard modules and the comparison on the exceptional deformation in §7.2 on the prescribed compact types.

The four hypotheses are the Hermitian criterion at real infinitesimal character, the ordinary correspondence in the indicated Cartan coordinates, the full linear discrete series induction, and the properties of the associated normalized integrals. In particular, the [ordinary correspondence](../AlgebraicFPP/PlaneCartanCorrespondence.lean) is a formulation of the input from [Salamanca-Riba and Vogan, Propositions 4.1 and 4.2 and Theorem 4.3](https://math.mit.edu/~dav/unitAMrev.pdf) for the selected pair. It requires occurrence in a dominant standard module with the prescribed discrete tensor. The identification of this formulation with the literature remains an obligation when applying the proposition.

**Proof.** Write the retained group in the form $\mathrm{Spin}_0(2r,2b+1)$ and put $m=b-r$. The compact coordinates on the paired planes have equal centres $\gamma_i$. The [support calculation](../AlgebraicFPP/PlaneSplitSupport.lean) and the [Cartan calculation](../AlgebraicFPP/PlaneCayleyParameter.lean) identify the two entries of the fine parameter on each pair and the compact entries on the unpaired odd axes. Relabelling within an equal centre does not change the compact weight. The discrete degree is determined by $k_i=2\gamma_i+1$. The factor $2$ in the split parameter $2x_i$ corresponds to the determinant on a real plane.

For a proper retained factor, apply [relative induction](../AlgebraicFPP/PlaneRelativeCorrespondent.lean) to the selected module at the projected weight. The selected constituent occurs as a subquotient of the induction from the fine module. Indeed, induction by stages supplies a constituent with the required compact type and infinitesimal character, and uniqueness identifies the inducing module. On the orthogonal ideal the outer half-sum vanishes. The [restriction of the covering product](../AlgebraicFPP/PlaneCoverRestriction.lean) is a direct sum of copies of the prescribed factor. Thus one can retain the representative of the fine parameter on this ideal, without replacing it by an arbitrary Weyl conjugate. If the retained factor is the whole group, the restriction is the identity.

The [ordinary correspondence](../AlgebraicFPP/PlaneCartanCorrespondence.lean) now gives the discrete inducing representation and occurrence in a dominant standard module. By [restriction](../AlgebraicFPP/PlaneRestrictedModule.lean) one obtains the selected constituent. Apply the normalized comparisons at the initial parameter and along the deformation, as above. The constructions for [a proper factor](../AlgebraicFPP/PlaneProjectedCutSeries.lean) and [the whole group](../AlgebraicFPP/PlaneProjectedWholeSeries.lean) give [the asserted family](../AlgebraicFPP/PlaneSeriesFromProjection.lean). $\square$

## One-dimensional inducing coefficients in §7.1

**Proposition.** Let $x$ and $I$ satisfy the motion conditions of §7.1. Fix a strictly positive initial grading refining $x$ and the direction of motion. Suppose the coefficient is a line and the prescribed compact type is lowest at the initial parameter. Assume the ordinary normalized integrals, their rank-one identifications and least-weight normalizations, complete reducibility with finite commutant at the zero parameter in the intermediate Levi, and the positive-image and equivalence theorems on its simple summands. Then the selection may be made on one summand throughout the ray. In odd split rank the Cartan comparison propagates from the initial point under the hypotheses of the opposition assertion.

**Proof.** At the interior parameter the equalities between signed coordinates persist along the ray. Hence induction by stages uses a fixed intermediate Levi. When the two row dimensions agree, a change of just one sign need not correspond to any restricted root. Indeed, an eigenmatrix supported on one axis commutes with the squares of all other axis matrices. These squares are the projections onto disjoint pairs of coordinates. The matrix is therefore block diagonal. Skew-adjointness gives zero diagonal entries, and the eigenmatrix equation on each pair forces both remaining entries to vanish if the eigenvalue is nonzero. Thus [no short root is crossed](../AlgebraicFPP/PrincipalMissingShort.lean). For actual crossings, [regularity and constancy](../AlgebraicFPP/PrincipalRegularLines.lean) follow by evaluation on the crossed coroots.

Select the summand by the initial lowest type. The compact restriction of its projection is constant by evaluation in stages. The long operator restricted to that summand has the positive standard image by [factorization](../AlgebraicFPP/PrincipalPositiveFactor.lean). In the odd case, an element reversing the initial parameter also reverses the moving parameter, by the equalities on opposite weight spaces, including the zero space. The same intertwiner on the inducing module therefore identifies its Cartan conjugate at every parameter. The [image comparison](../AlgebraicFPP/PrincipalImages.lean) and [change of split coordinates](../AlgebraicFPP/PrincipalInitialSeries.lean) give the assertion. $\square$

The initial correspondence, the lowest-type condition and the ordinary induction results in this proposition must be supplied for the representations in question.

## The fine coefficient and the lowest type in §7.1

**Proposition.** Suppose the signature has row dimensions $c+d,c$, with $c>0$ and $d\in\{0,1\}$. Choose a regular positive split grading and the spin type on the two rows. Under the signature action and connectedness hypotheses of [the stabilizer calculation](../AlgebraicFPP/PrincipalStabilizer.lean), every irreducible compact constituent of its restriction to the centralizer of the grading is one-dimensional.

**Proof.** On the two lines of the $i$th paired axis the orthogonal matrix of a centralizing element has the same eigenvalue $s_i$, where $s_i^2=1$. Consequently the infinitesimal rotations in the $ij$ planes of the two rows both transform by $s_i s_j$. Their product commutes with the stabilizer. On the spin tensor the simultaneous half-turn is four times this product, with the signs of the half-turns fixed by the two row conventions. These half-turns generate the paired even sign changes by [pairing the negative entries](../AlgebraicFPP/PrincipalPairedTurns.lean).

The simultaneous eigenspaces for the paired signs in the dual spin tensor have dimension at most one. They are stable under the stabilizer by [covariance](../AlgebraicFPP/PrincipalSimultaneous.lean). A nonzero map of a simple constituent into the spin type has nonzero pairing with some such eigenvector. The kernel of this functional is invariant and proper, hence zero. This proves [the assertion](../AlgebraicFPP/PrincipalFineType.lean). $\square$

**Corollary.** Suppose that a simple subquotient of this principal series contains the prescribed spin type, under the signature, compact torus and norm hypotheses of [the minimum calculation](../AlgebraicFPP/PrincipalMinimum.lean). The type is lowest in the full principal series.

**Proof.** The nontrivial central half-turn acts by a scalar on the inducing line. Occurrence fixes this scalar to be $-1$, so all compact types of the series have half-integral coordinates. The [norm comparison](../AlgebraicFPP/PrincipalTypeNorm.lean) attains the minimum at the prescribed coordinates of absolute value $1/2$. $\square$

For the irreducible module itself, [the lowest weight calculation](../AlgebraicFPP/PrincipalSpinWeight.lean) and [the projection calculation](../AlgebraicFPP/PrincipalZeroProjection.lean) give the fine weight and its zero projection. The choice of [orientation](../AlgebraicFPP/PrincipalFrameOrder.lean) leaves the short side unchanged.

## The genuine principal images in §7.1

**Proposition.** Assume the [ordinary correspondence for a fine principal series and the properties of the normalized integrals](../AlgebraicFPP/PrincipalCorrespondence.lean). If the prescribed genuine lowest weight has at least one site of content zero, its principal images have the prescribed compact types and infinitesimal character, for each admissible motion.

**Proof.** Suppose first that all contents vanish. The [full Cartan coordinates](../AlgebraicFPP/PrincipalWholeSpectrum.lean) give the absolute values of the split parameters. The signed eigenvectors on the paired planes give a change of basis to the split Cartan. When there is an unpaired axis, the corresponding entry is read in the normalized coordinate. A permutation of the longer row makes [the determinant of the change of basis](../AlgebraicFPP/PrincipalOriented.lean) equal to one. Indeed the existence of the moving set implies that the total dimension exceeds two, so the longer row admits both signs of permutations. Apply [the ordinary correspondence in that orientation](../AlgebraicFPP/PrincipalInitialChoice.lean) and [the image calculation on the ordered face](../AlgebraicFPP/PrincipalAtOrientedAxes.lean).

Suppose next that some but not all contents vanish. On the selected Levi the [orthogonal ideal](../AlgebraicFPP/PrincipalFactorAxis.lean) has exactly the axes of the retained signature. The [order of the zero sites](../AlgebraicFPP/PrincipalZeroOrder.lean) identifies its infinitesimal character with [the restriction of the shifted parameter](../AlgebraicFPP/PrincipalTailSpectrum.lean). Use [the same choice of orientation on this factor](../AlgebraicFPP/PrincipalRetainedProjection.lean), preserving the prescribed short side. The [normalized coordinates](../AlgebraicFPP/PrincipalAxisReading.lean) are intrinsic to the embedded Cartan subalgebra. Hence [the two changes of grading](../AlgebraicFPP/PrincipalAfterProjection.lean) preserve the computed parameter. This proves [the assertion in both cases](../AlgebraicFPP/PrincipalGenuineLines.lean). $\square$

The [ordinary correspondence](../AlgebraicFPP/PrincipalCorrespondence.lean) includes passage to dominant Langlands order for the prescribed module. The [normalized integral hypothesis](../AlgebraicFPP/PrincipalFactors.lean) uses the compact realization, with the rank-one comparison on each crossed wall, the zero-parameter commuting algebra and the Langlands image on a selected summand. These are explicit formulations of the inputs associated with items 2, 5, 13 and 14 in the catalogue. The identification with these references must include the indicated ordering, orientation and normalization.

## Ordered operators for the integral case of §6

**Definition.** A block is a real line or one of the two-dimensional real spaces carrying a discrete-series parameter. Write $m_i$ for its dimension. Use the [sum of its split axes](../AlgebraicFPP/IntegralFlagFrame.lean) as the split generator of the block. In these coordinates the determinant character of exponent $z_i$ has differential $m_i z_i$ on that generator.

**Proposition.** Assume the [normalized integrals on the closed cone](../AlgebraicFPP/IntegralFlagIntegrals.lean), their [single-wall action](../AlgebraicFPP/IntegralFlagComplementary.lean) on the compact types of the detecting columns, and the positive-image and tempered decomposition hypotheses of [induction in stages](../AlgebraicFPP/IntegralFlagOnFace.lean). For every admissible deformation the compact identifications give the ordered product on these types.

**Proof.** The [coroot calculation](../AlgebraicFPP/IntegralFlagRegular.lean) shows that the whole ray belongs to the appropriate cones. The [active crossings](../AlgebraicFPP/IntegralFlagActive.lean) are two-line, line-plane or end crossings. In equal dimensions the formal end crossing has [no corresponding restricted root](../AlgebraicFPP/IntegralFlagMissingShort.lean), so the reverse integral is regular and [inverts the forward map](../AlgebraicFPP/IntegralFlagInverse.lean). Crossings with constant parameter give the [fixed part of the operator](../AlgebraicFPP/IntegralFlagFixed.lean). The [positive-image comparison](../AlgebraicFPP/IntegralFlagOnFace.lean) therefore gives the [ordered product](../AlgebraicFPP/IntegralFlagProduct.lean) on every required compact type. $\square$

The single-wall action and the choice of inducing data for each integral representation remain hypotheses of this proposition.

## Restriction to a single wall in Proposition 6.4

**Proposition.** Suppose that the normalized standard integrals have the [rank-one restrictions](../AlgebraicFPP/IntegralFlagSeparation.lean) in the compact picture. Assume that the reverse operator is regular at a missing short root. For each admissible motion the operators at all complementary crossings are invertible on the multiplicity spaces of the prescribed column types.

**Proof.** Let $u$ denote the oriented parameter at the crossing. A compact constituent of a column embeds in the tensor product of the defining representation of the large row with the column representation of the small row. A nonzero simultaneous weight in the image of a restriction lifts to a [weight in this tensor product](../AlgebraicFPP/IntegralFlagColumnImage.lean). The degrees contributed by the other discrete planes are bounded below by their inducing degrees.

For [two lines](../AlgebraicFPP/IntegralFlagTwoLines.lean) the absolute circle weight is at most two. Its parity is that of the inducing character. The even and odd transition formulas exclude a kernel for $u>1$. For a line and a plane of degree $l$, the [highest circle weight](../AlgebraicFPP/IntegralFlagPlaneRotation.lean) is at most $l+1$. The discrete series requires degree at least $l$. The [three-axis transition](../AlgebraicFPP/IntegralFlagThreeAxes.lean) is nonzero on both degrees for $u>(l+1)/2$, in either orientation. If the restriction of a finite-dimensional image were annihilated, a nonzero image would contain a [simple constituent](../AlgebraicFPP/IntegralFlagPlaneKernel.lean) contradicting this nonvanishing. At a [spherical end](../AlgebraicFPP/IntegralFlagSpherical.lean) only constants and linear functions occur, and $u>d/2$ suffices. The case $d=0$ uses the reverse integral.

The restrictions separate sections. Thus the map on each multiplicity space is injective. The two spaces have the same finite dimension by compact change of order. This proves [the assertion](../AlgebraicFPP/IntegralFlagLocal.lean). $\square$

The hypotheses on restrictions refer to the operator before the compact type and the deformation are chosen. They include the local rotation actions, compatibility of the restrictions with the single-wall integral, and the normalization at the least degree. The assertion proves the requisite ranks from these hypotheses.

## The selected quotient and the two compact rows in §6

**Proposition.** Let \(J\) be a simple quotient of the standard module at the initial parameter, and let \(U\) be a lowest compact type of \(J\). Suppose that the zero-parameter commutant, the positive Langlands image property on each simple tempered summand, and the rank restrictions of the preceding calculation hold. Then a fixed summand of the compact picture gives the prescribed image on the ray, with initial member isomorphic to \(J\).

**Proof.** Lift a nonzero map from \(U\) to the standard module along the given quotient. The component maps of the lift have finite support in the [compact multiplicity space](../AlgebraicFPP/IntegralFlagCompactCopy.lean). At least one simple tempered summand has nonzero composite with the quotient, since otherwise the lift would have zero composite. Simplicity makes that composite [surjective](../AlgebraicFPP/IntegralFlagSurjection.lean). The lowest type of the quotient is lowest on the selected summand. The [commutation identity](../AlgebraicFPP/IntegralFlagPositivePieces.lean) identifies the restriction of the operator to this summand. Its compact projector is stationary. The [positive image and rank calculation](../AlgebraicFPP/IntegralFlagSelectedImage.lean) now gives the assertion. \(\square\)

**Lemma.** The two defining representations of the compact rows admit an equivariant projection from the adjoint representation to their tensor product which takes each prescribed split line to its corresponding elementary tensor. Rotations of the free real axes can be chosen to fix the initial isotropic vectors and the other row.

**Proof.** The [two rational row representations](../AlgebraicFPP/IntegralFlagPairedRows.lean) have commuting infinitesimal plane actions. Their invariant bilinear forms follow by connectedness. The [tensor inclusion](../AlgebraicFPP/IntegralFlagInsertion.lean) intertwines each plane generator and hence the whole compact Lie algebra. Reductivity gives a retraction. The action on the [numbered bases](../AlgebraicFPP/IntegralFlagProjection.lean) fixes its normalization on each line. [Real plane rotations](../AlgebraicFPP/IntegralFlagRowRotations.lean) on the complementary axes preserve both vectors of every prescribed pair. \(\square\)

**Remark.** In the case of a central cover, the [position of a shifted type](../AlgebraicFPP/IntegralFlagPositions.lean) is needed only when that type occurs. In [the integral series](../ClassicalFPP/SectionSixOrdinaryData.lean) the direct product construction is retained. The alternative using these positions requires trivial full turns on the original compact planes. This requirement is [independent of orientation](../AlgebraicFPP/IntegralFlagFullTurn.lean), and the [obstruction for a nontrivial full turn](../AlgebraicFPP/SpinResidualObstruction.lean) still holds.

## The selected quotient at the origin in §6

**Proposition.** Fix the retained spectrum and an ordering of the ordinary blocks by distinct positive grading values which respects strict inequalities of their exponents. Suppose the prescribed module is a simple quotient of the standard module in this order. Under the flag, coefficient and factor hypotheses of [selected_all](../AlgebraicFPP/IntegralFlagSelectedAll.lean), every admissible motion has the required selected image on the given lowest type and the designated column types.

**Proof.** [Evaluation at the origin](../AlgebraicFPP/IntegralFlagOrigin.lean) transports the quotient map to the initial member of the moving family. The order refines the order of the moving parameters by admissibility. Apply [selection on that order](../AlgebraicFPP/IntegralFlagSelected.lean). The compact types do not depend on the choice of an ordering of the axes. Indeed [conjugacy on the two rows](../AlgebraicFPP/IntegralFlagRowConjugacy.lean) identifies the matrix entries, and [transport of the positive system](../AlgebraicFPP/IntegralFlagReselection.lean) preserves the shifted norm and its minimizers. $\square$

With the retained factor, the specified inducing weight and the symmetry of the frame, [on_chamber](../AlgebraicFPP/IntegralFlagChamberSeries.lean) gives the ordinary series of §6. The proposition uses the initial quotient. Its existence for the prescribed inducing data is a separate assertion.

## The terminal line in the integral family

Let $c+d$ and $c$ be the dimensions of the two defining orthogonal spaces in the retained factor, with $d\geq 0$. Order the inducing blocks by distinct positive grading values refining the weak order of the initial exponents. A terminal block is the block of least grading value. Let $\theta$ denote the Cartan involution. The unshifted coefficient is the representation of the Levi before insertion of the real characters.

**Proposition.** Suppose that a real line is present and that an admissible motion exists. Assume the connected compact realization and the defining row actions of [§6](../AlgebraicFPP/IntegralTerminalSymmetry.lean). Suppose that the differential of the unshifted coefficient depends only on the restrictions of the matrices to the discrete planes, and that its compact action factors through the second row. There is a single compact element $k$ for which $\mathrm{Ad}(k)\theta$ preserves the initial parabolic, the unshifted coefficient, the normalizing character, the initial real character and every admissible deformation direction.

**Proof.** If $c+d$ is even, take $-1$ on the first row and $1$ on the second. If $c+d$ is odd and $d>0$, omit one unused axis of the first row from the reversal. Both transformations are [products of rotations](../AlgebraicFPP/IntegralTerminalChoice.lean). Composing with $\theta$ fixes all split axes and [all matrix entries on each discrete plane](../AlgebraicFPP/IntegralTerminalPlanes.lean).

Suppose that $d=0$ and $c$ is odd. Then there are no discrete planes. Admissibility provides a stationary zero exponent. Since the exponents are nonnegative, the terminal exponent is zero. The strict separation in the definition of an admissible set excludes the [terminal line](../AlgebraicFPP/IntegralTerminalZero.lean) from every such set. Reverse all first-row axes except the one belonging to this line. After composition with $\theta$ only the terminal grading coordinate changes sign. The only [interchange in the signed order](../AlgebraicFPP/IntegralTerminalGrade.lean) is between the two signs of that coordinate. There is no restricted root supported on it alone. Hence the [parabolic is unchanged](../AlgebraicFPP/IntegralTerminalParabolic.lean).

In each case the [projection to the Levi](../AlgebraicFPP/IntegralTerminalMap.lean) is equivariant and the trace on the nilradical is preserved. Conjugation permutes the [entire compact stabilizer](../AlgebraicFPP/IntegralTerminalStabilizer.lean) and fixes its second-row image. The hypotheses on the coefficient therefore give the required intertwining identities. The split coordinates on which the initial character or a moving direction is supported are fixed by the [same transformation](../AlgebraicFPP/IntegralTerminalOdd.lean). This proves the proposition. $\square$

**Corollary.** Under the remaining hypotheses of [the chamber theorem](../AlgebraicFPP/IntegralFlagChamberSeries.lean), the ordinary family follows from the preceding coefficient conditions and a single nonzero extremal functional for a positive Cartan in the parabolic containing the real split lines, with real infinitesimal character of the initial quotient.

**Proof.** Apply the [initial functional lemma](../AlgebraicFPP/OrientedWeightFamily.lean) to the given quotient. It supplies the weights in every moving direction. The proposition supplies the symmetry, and [the chamber theorem applies](../AlgebraicFPP/IntegralTerminalSeries.lean). $\square$

## Scope after the genuine principal images

The [catalogue](../../docs/knowledge/paper/admissions.md) states general results on the Langlands image, normalized operators, fine inducing data and the commuting algebra. Their specialization requires additional identifications.

* For [the integral assertion](../AlgebraicFPP/OrthogonalQuotientImages.lean), [the proof on the retained factor](../AlgebraicFPP/IntegralOrdinaryDescent.lean) identifies the inducing character and compact axes and constructs the sorted family for each admissible motion. The [four ordinary induction statements and their references](IntegralOrdinaryReferences.md) are recorded separately.
* In [the genuine assertion](../AlgebraicFPP/SpinImagesAfterDescent.lean), [the reduction to lines](../AlgebraicFPP/PlaneDescent.lean) and the preceding proposition cover the two complementary cases.

The [resulting implication](../AlgebraicFPP/PrincipalDescent.lean) has hypotheses `PlaneInductionTheorems`, `SplitOrdinaryCorrespondence`, `FinePrincipalIntegrals` and `IntegralProjectionTheorem`. Its conclusion supplies both components of [OrthogonalImagesByDescent](../AlgebraicFPP/OrthogonalDescent.lean).

The last hypothesis is supplied by [`SectionSix.integral_projection`](../AlgebraicFPP/IntegralOrdinaryReferences.lean) on the group with trivial common full rotation. The three hypotheses for the genuine case remain separate.

## Verification

Lean 4.33.0 checked the descent proofs, [Theorem 1.1](../AlgebraicFPP/Paper.lean), [Corollary 10.2](../AlgebraicFPP/ClassicalCasesCorollary102.lean) and the [list of applications](../AlgebraicFPP/Applications.lean) at trust level zero. All 92 results in the list depend only on `propext`, `Classical.choice` and `Quot.sound`. These dependencies refer to the implications with their stated hypotheses.

The 24 files in the verification of [SpinPrincipalInput](../AlgebraicFPP/SpinPrincipalInput.lean) and its consequences were checked using previously compiled dependencies outside this set. The thirty directly imported earlier FPP sources of the four descent files and the two main applications agree with this revision up to line endings and the reorganization of the SharedGK imports. In the verification copies the older name `SharedGK.Basic` corresponds to `SharedGK.Modules.Basic` here. The earlier eight checks of the obstruction and auxiliary results used the same convention.
