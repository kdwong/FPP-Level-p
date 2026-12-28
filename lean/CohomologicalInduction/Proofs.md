# Proofs in algebraic cohomological induction

[Knapp–Vogan library](../CohomologicalInduction.md) · [Formalized properties](README.md) · [Subject index](../SharedGK/README.md)

## Definitions

Let $H$ be a Harish–Chandra pair with complex algebraic group $K$ and complex Lie algebra $\mathfrak g$. The definitions of `HarishChandraPair`, `IsGKModule` and `IsHarishChandraModule` are those of `LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules`. All multiplicities refer to the full group, including its group of components.

Write $H=(\mathfrak g,K)$. We use ABPTV's abelian category `Langlands.HarishChandra.GK H` and its full Serre subcategory `Langlands.HarishChandra.HC H`. An object of the first category consists of a rational $K$-action and a complex Lie algebra action satisfying the adjoint and differential compatibility relations. A morphism is a complex-linear map intertwining both actions. The second category imposes finite generation over $U(\mathfrak g)$ and finiteness of all compact multiplicities. The equivalence `GK.isHC_iff` identifies this condition with `IsHarishChandraModule` for the two actions of the given object. Simplicity and subquotients in the ambient category agree with the corresponding notions for the joint action. Simplicity of an object of the Serre subcategory can be tested in the ambient category.

The equivalence `Langlands.HarishChandra.comoduleEquivalence` identifies rational $K$-representations with comodules over $\mathbb C[K]$. In particular each object $X$ has a unique compact coaction inducing its prescribed $K$-action. A morphism in `GK H` intertwines these coactions. The constructions below take place in the category of joint actions. For a pair in the first universe, the injective presentations allow arbitrary module universes. The projective presentations and the derived induction functors here use modules in the first universe.

**Definition (coordinates of a pair).** Let $A$ be a commutative complex bialgebra with counit $\varepsilon$, and write $\mathfrak k_A$ for the Lie algebra of derivations from $A$ to $\mathbb C$ at $\varepsilon$. Evaluation at the identity identifies the Lie algebra of invariant derivations of $A$ with $\mathfrak k_A$. Under this identification the bracket is the [commutator for convolution](../ClassicalFPP/RationalLieAction.lean). The data $P$ of [complex coordinates](../SharedGK/Coordinates.lean) consist of a Lie homomorphism $\iota:\mathfrak k_A\to\mathfrak g$ and a right $A$-coaction on $\mathfrak g$. A presentation $R$ of $P$ specifies an algebraic Harish–Chandra pair $H=(\mathfrak g,K)$, a bialgebra isomorphism $A\simeq\mathbb C[K]$ and a surjection $\operatorname{Lie}(K)\to\mathfrak k_A$ compatible with differentiation. Under these identifications $\iota$ induces the prescribed embedding of $\operatorname{Lie}(K)$ and the coaction on $\mathfrak g$ induces the adjoint action.

**Lemma (the underlying category).** Fix a presentation $R$ of $P$. The category denoted by `Representations P` is `GK R.pair`. For a right $A$-coaction $c$ on a complex vector space $V$, let $\rho_c$ be its induced $K$-action. Given a Lie algebra action $\sigma$ on $V$, the compatibility and Harish–Chandra conditions in these coordinates are precisely `IsGKModule R.pair` and `IsHarishChandraModule R.pair` applied to $\rho_c$ and $\sigma$, respectively.

**Proof.** The [definitions](../SharedGK/Basic.lean) give `Representations P` by abbreviation of `GK R.pair`, and the two predicates by abbreviation of the corresponding predicates on $\rho_c$ and $\sigma$. Given a proof of compatibility, `ofCoefficients` is the object `ofActions` for these actions. The compact coaction of this object equals $c$ by uniqueness of the coefficient map. For an object $Z$ of the Serre subcategory, [`inCoordinates R Z`](../AlgebraicFPP/HCObject.lean) denotes `Z.obj`, the underlying object of the ambient category. $\square$

## The adjoints and the resolutions

**Lemma (right adjoint to restriction).** Let $J=(\mathfrak h,L)$, and let $a:L\to K$ and $b:\mathfrak h\to\mathfrak g$ be homomorphisms such that precomposition of the two actions defines restriction $\operatorname{Res}:\mathrm{GK}(H)\to\mathrm{GK}(J)$. For $Z\in\mathrm{GK}(J)$ let $M$ be the free monoid on the disjoint union of $K$ and $\mathfrak g$. Denote the corresponding letters by $[k]$ and $[X]$, respectively. The action on functions $M\to Z$ is $(T_m f)(n)=f(nm)$. Let $C(Z)$ be the largest joint subrepresentation for $H$ in the subspace defined by
$$
f([a(l)])=l f(1),\qquad f([b(Y)])=Y f(1)
\quad(l\in L,\ Y\in\mathfrak h).
$$
Then $C$ is right adjoint to $\operatorname{Res}$.

**Proof.** The subspace $C(Z)$ consists of the functions all of whose translates satisfy the two displayed identities and the defining relations of a joint action in `Langlands.HarishChandra.Relations`. The latter include finite-dimensionality of the span of each compact orbit and regularity of its matrix coefficients with prescribed differential. The conditions are linear, and right translation preserves the resulting space. By `exists_joint_iff` the restricted operators give an object of $\mathrm{GK}(H)$. Every joint subrepresentation satisfying the two identities is contained in this space.

For $X\in\mathrm{GK}(H)$ write $\rho_X(m)$ for the action of a word $m$. A morphism $u:\operatorname{Res}X\to Z$ determines the map
$$
x\longmapsto \bigl(m\longmapsto u(\rho_X(m)x)\bigr).
$$
This map commutes with translation by the multiplication law for $\rho_X$. Its values satisfy the two identities by the equivariance of $u$, and satisfy the joint relations by `Relations.map`. Conversely, evaluation at the empty word takes any morphism $X\to C(Z)$ to a morphism $\operatorname{Res}X\to Z$. The two constructions are inverse since $(T_m f)(1)=f(m)$, and they are natural in both variables. $\square$

Taking $a$ to be the identity gives rational Lie coinduction. Taking $b$ to be the identity gives the Zuckerman functor. These adjunctions are `Stable.coinductionAdjunction` and `CompactMap.zuckermanAdjunction`.

**Proposition (resolutions).** The category $\mathrm{GK}(H)$ has enough injectives and enough projectives in the universes specified above.

**Proof.** Omit the two additional identities in the lemma and take the target to be a vector space $V$. The resulting object is right adjoint to passage to the underlying vector space. It is injective since linear maps extend across injections of vector spaces. With $V=X$, the coefficient map associated to the identity of $X$ is monic, since evaluation at $1$ is its linear left inverse.

Let $\mathfrak k$ be the image in $\mathfrak g$ of the Lie algebra of $K$. Every object for $(\mathfrak k,K)$ is projective. Indeed, complete reducibility of rational $K$-representations gives an equivariant section of every epimorphism, and differentiating this section shows that it intertwines $\mathfrak k$. The left adjoint to restriction is
$$
Z\longmapsto U(\mathfrak g)\otimes_{U(\mathfrak k)}Z
$$
with its diagonal compact action. Its adjunction follows by evaluation at $1\otimes z$ and extension by the enveloping algebra action. Since restriction preserves epimorphisms, the induced object is projective. For $Z=\operatorname{Res}X$ the counit is surjective, since $1\otimes x$ maps to $x$. This supplies a projective presentation of $X$. $\square$

The two resolutions are `GK.injectiveResolution` and `GK.projectiveResolution`. Their terms need not satisfy either Harish–Chandra finiteness condition.

**Lemma (Bernstein adjunction).** Suppose that $J=(\mathfrak g,L)$ and that $L\to K$ is a compatible compact homomorphism. Let $A$ and $B$ denote the Hecke algebras of $H$ and $J$. The homomorphism supplies a right $B$-action on $A$ commuting with left multiplication by $A$. The functor $Z\mapsto A\otimes_B Z$ is left adjoint to the functor assigning to $X$ the locally unital part of $\operatorname{Hom}_A(A,X)$.

**Proof.** On $\operatorname{Hom}_A(A,X)$ the action is $(b f)(a)=f(ab)$. The locally unital part consists of those vectors fixed by every sufficiently large finite sum of the mutually orthogonal compact isotypic projections for $L$. A morphism $F:A\otimes_B Z\to X$ gives $z\mapsto(a\mapsto F(a\otimes z))$. This map intertwines the $B$-action by the balancing relation. Its range is locally unital since $Z$ is locally unital. Conversely, evaluation of such an intertwiner gives a balanced map, and the two correspondences are inverse. The recovery of the two joint actions from locally unital Hecke actions identifies the Hecke intertwiners with the morphisms in the two categories by `GK.heckeHomEquiv`. This proves `CompactMap.bernsteinAdjunction`. $\square$

## Normalized induction

Suppose $J$ is the pair obtained by replacing $K$ by an algebraic subgroup $L$. Let $\mathfrak q$ and $\overline{\mathfrak q}$ be opposed $L$-stable subalgebras with common Levi subalgebra $\mathfrak l$ and equivariant projections onto $\mathfrak l$. Put $\mathfrak u=\ker(\mathfrak q\to\mathfrak l)$. The determinant character of $\mathfrak u$ has differential $X\mapsto\operatorname{tr}(\operatorname{ad}(X)|_{\mathfrak u})$.

For a module $Z$ of $(\mathfrak l,L)$, tensor with this determinant character and inflate along the appropriate projection. On the right one then applies rational Lie coinduction from $\mathfrak q$ followed by the right derived Zuckerman functor. On the left one applies Lie induction from $\overline{\mathfrak q}$ followed by the left derived Bernstein functor. Ordinary restriction is left adjoint to the Zuckerman functor. The Bernstein functor is left adjoint to completed restriction.

The general constructions are `HarishChandraPair.CompactMap.rightCohomologicalInduction` and `HarishChandraPair.CompactMap.leftCohomologicalInduction`. In the FPP application, `ClassicalFPP.ABPTV.rightInductionIdentity` and `ClassicalFPP.ABPTV.leftInductionIdentity` compare the constructions in every degree with the explicit coordinate formulas. The comparison changes the presentation of the same pair. It preserves the two actions on the underlying spaces.

For the full parabolic take both subalgebras equal to $\mathfrak g$, both projections equal to the identity and $L=K$. The kernel of each projection is zero, so its determinant character is trivial and its infinitesimal trace vanishes. Restriction to the full Lie subalgebra is fully faithful. The adjunction unit for coinduction and the adjunction counit for induction are therefore isomorphisms. The Zuckerman functor is the right adjoint of the identity up to natural isomorphism.

In every positive degree both derived functors vanish when the compact homomorphism is the identity. Indeed, the two ordinary compact functors are naturally isomorphic to the identity and hence preserve exactness of the corresponding resolutions. This remains true if the Lie subalgebras are proper. See `FullParabolic.rightInduction_succ` and `FullParabolic.leftInduction_succ` in `SharedGK.FixedCompactGroup`.

For the Bernstein functor let $\mathcal H$ be the Hecke algebra of the pair. The map $\mathcal H\otimes_{\mathcal H} V\to V$ given by $a\otimes v\mapsto av$ is surjective because every vector has a local identity. If $\sum_i a_i v_i=0$, choose a local identity $e$ on the corresponding tensor. The balancing relation gives
$$
\sum_i a_i\otimes v_i=\sum_i ea_i\otimes v_i=e\otimes\sum_i a_i v_i=0.
$$
Evaluation thus gives a natural isomorphism. Passing to degree zero yields the two natural isomorphisms `FullParabolic.inductionIso` and `FullParabolic.leftInductionIso` on the common category.

**Remark on the hypotheses for the coefficient calculations.** A coefficient system consists of a commutative complex bialgebra $A$, an adjoint coaction on $\mathfrak g$ and a map $\iota:\operatorname{Lie}(A)\to\mathfrak g$ from the Lie algebra of invariant derivations. An algebraic presentation identifies $A$ with the coordinate bialgebra of a complex algebraic group and identifies its infinitesimal action and adjoint coaction with those of a Harish–Chandra pair. Thus the complex points must separate the elements of $A$, and $\iota$ must be injective. Indeed, given $\iota(X)=\iota(Y)$, lift $X,Y$ through the surjective map on tangent spaces of a presentation. The resulting elements have the same image under the embedding of the compact Lie algebra, hence are equal. This is `GKCoordinates.Presentation.injective`.

**Lemma.** Fix an algebraic presentation $R$ of a coefficient system $P$ and write $H$ for the resulting Harish–Chandra pair. Let $X$ be an object of $\mathrm{GK}(H)$ with compact action $\pi_X$. There is a unique $A$-coaction $c_X$ on $X$ such that
$$
(\operatorname{id}_X\otimes\operatorname{ev}_k)c_X(v)=\pi_X(k)v
\quad(k\in K,\ v\in X),
$$
where $\operatorname{ev}_k$ denotes evaluation at $k$ under the identification $A\simeq\mathbb C[K]$. A linear map $f:X\to Y$ between two such objects intertwines the compact actions if and only if $(f\otimes\operatorname{id}_A)c_X=c_Y f$.

**Proof.** The rationality of $\pi_X$ gives the coaction by the equivalence for rational representations of $K$. Transport the coefficient factor along $\mathbb C[K]\simeq A$. For uniqueness, fix $v$ and write the difference of the two proposed values at $v$ as $\sum_i v_i\otimes a_i$ with the $v_i$ linearly independent. Evaluation at each $k$ annihilates this tensor, so $\operatorname{ev}_k(a_i)=0$ for all $i$ and all $k$. Separation by the complex points gives $a_i=0$ for each $i$. The same argument applied to $(f\otimes\operatorname{id}_A)c_X(v)-c_Y(fv)$ proves the assertion about intertwiners. $\square$

The notation `Representations P` in [SharedGK.Basic](../SharedGK/Basic.lean) abbreviates `Langlands.HarishChandra.GK R.pair`. The coaction in the lemma is determined by the object of this category. The compatibility and Harish–Chandra conditions are `IsGKModule` and `IsHarishChandraModule` for its two actions. The comparison isomorphisms for induction therefore compare functors on the same categories. The arguments for simple subquotients, lowest types, invariant forms and signatures use these very objects.

A change of coordinates for which the infinitesimal inclusion acquires a nonzero kernel cannot by itself define a Harish–Chandra pair. For simultaneous restriction of the Lie algebra and the compact group one may nevertheless pull back the two actions on the original vector space. The differential and adjoint identities are then checked for the source and target pairs. This construction requires no intermediate category.

## The compact bottom-layer morphism

Write $\mathfrak k=\operatorname{Lie}(K)$ and $\mathfrak r=\mathfrak k\cap\overline{\mathfrak q}$. For a module $Z$ of $(\mathfrak l,L)$ put $Z^\#=Z\otimes\det(\mathfrak u)$. Regard $Z^\#$ as a module of either parabolic by inflation along its projection onto $\mathfrak l$. Denote by $D(Z)$ the rational coinduction from $\mathfrak q$ to $\mathfrak g$ of $Z^\#$, with compact group $L$.

**Lemma.** There is a unique $(\mathfrak g,L)$-morphism
$$
j_Z\colon U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z^\#
\longrightarrow D(Z)
$$
whose composite with evaluation at $1$ takes $1\otimes z$ to $z$ for every $z\in Z^\#$.

**Proof.** The Poincaré–Birkhoff–Witt decomposition for the two opposed parabolics yields a $\mathfrak q$-equivariant map from the tensor product to $Z^\#$ with the specified values. The corresponding projection is equivariant under $L$ because $L$ stabilizes the two parabolics and their common Levi subalgebra. By the adjunction for rational coinduction this map determines $j_Z$. The equality $\mathfrak g=\mathfrak q+\overline{\mathfrak q}$ implies that the vectors $1\otimes z$ generate the tensor product over $U(\mathfrak q)$. Hence the evaluation map, and therefore $j_Z$, is unique. $\square$

Let $f_Z$ be the composite
$$
U(\mathfrak k)\otimes_{U(\mathfrak r)} Z^\#
\longrightarrow
\operatorname{Res}_{\mathfrak k}\bigl(U(\mathfrak g)
  \otimes_{U(\overline{\mathfrak q})} Z^\#\bigr)
\xrightarrow{\operatorname{Res}_{\mathfrak k}j_Z}
\operatorname{Res}_{\mathfrak k}D(Z).
$$
The first arrow is induced by the inclusion of the enveloping algebras. For $\mathfrak a=\mathfrak g,\mathfrak k$, let $\Gamma_{\mathfrak a}$ be the right adjoint to restriction from $K$ to $L$ with Lie algebra $\mathfrak a$.

**Proposition.** In every degree $n\geq 0$ there is a natural isomorphism
$$
\beta_n\colon
\operatorname{Res}_{\mathfrak k} R^n\Gamma_{\mathfrak g}
\xrightarrow{\;\sim\;}
R^n\Gamma_{\mathfrak k}\operatorname{Res}_{\mathfrak k}.
$$
For $s=\dim(\mathfrak u\cap\mathfrak k)$ the bottom-layer morphism is
$$
b_Z=\beta_s(D(Z))^{-1}\circ R^s\Gamma_{\mathfrak k}(f_Z).
$$
If $Z$ is presented by its matrix coefficients, the two descriptions give the same subspace of the induced object.

**Proof.** Lie induction from $\mathfrak k$ commutes with compact restriction on the generating vectors and hence on the balanced tensor product. Taking right adjoints gives $\beta_0$. The Poincaré–Birkhoff–Witt theorem gives exactness of Lie induction, so its right adjoint, Lie restriction, preserves injectives. Restricting an injective resolution therefore gives $\beta_n$. Evaluation of the coefficient maps preserves the adjunction counits. By the lemma the resulting map agrees with $j_Z$, and the map of compact inductions agrees on the generators. Applying the two comparisons of injective resolutions gives the equality of the two bottom-layer maps after the canonical isomorphism of their sources. Precomposition with this isomorphism preserves the range. $\square$

The relevant declarations are `ClassicalFPP.ABPTV.bottomLayerOnGK`, `ClassicalFPP.ABPTV.compactEvaluation_derived_square`, `ClassicalFPP.ABPTV.bottomLayer_evaluation` and `ClassicalFPP.ABPTV.bottomLayerOnGK_range`.

For the selected constituent, let $i:S\hookrightarrow M$ and $q:S\twoheadrightarrow Y$ exhibit $Y$ as a subquotient of the right derived induced object $M$. If $b$ denotes the compact bottom-layer map, its image in $Y$ is $q(i^{-1}(\operatorname{im} b))$. The identities `ClassicalFPP.ABPTV.imageInQuotient_eq` and `ClassicalFPP.ABPTV.selectedImage_eq` identify this subspace with the one calculated by matrix coefficients. Indeed the same isomorphism of induced objects occurs after $i$ and after $b$, and the preceding proposition identifies the two ranges. The reverse passage is `ClassicalFPP.ABPTV.readSelection_image`.

## Hermitian duality and restriction

Retain the parabolic and the compact Levi group $L$. Assume the [Cartan hypotheses of Theorem 2.3](../verification/README.md), and fix compatible conjugations and normalized left integrals for the linearly reductive groups $K$ and $L$. For $\mathfrak a\in\{\mathfrak g,\mathfrak k\}$ let $\mathcal B_{\mathfrak a}$ and $\Gamma_{\mathfrak a}$ denote the Bernstein and Zuckerman functors from $(\mathfrak a,L)$ to $(\mathfrak a,K)$. Let $U$ and $V$ denote restriction of the Lie algebra to $\mathfrak k$ at fixed group $K$ and $L$, respectively. Write $D_{\mathfrak a,G}$ for the restricted Hermitian dual for $G\in\{K,L\}$, namely the rational part of the space of conjugate-linear functionals, with the dual actions defined by the real structure. Restriction gives evaluation-preserving natural isomorphisms
$$
u\colon U D_{\mathfrak g,K}\longrightarrow D_{\mathfrak k,K} U,\qquad
v\colon V D_{\mathfrak g,L}\longrightarrow D_{\mathfrak k,L} V.
$$
Here and below a contravariant functor applied to a morphism reverses its direction.

**Proposition.** For $n\geq 0$ write $B_{\mathfrak a,n}=L_n\mathcal B_{\mathfrak a}$ and $Z_{\mathfrak a,n}=R^n\Gamma_{\mathfrak a}$. Denote the comparison with restriction by $\alpha_n\colon U B_{\mathfrak g,n}\simeq B_{\mathfrak k,n}V$ and $\beta_n\colon U Z_{\mathfrak g,n}\simeq Z_{\mathfrak k,n}V$. The natural Hermitian comparison
$$
\delta_{\mathfrak a,n}\colon D_{\mathfrak a,K} B_{\mathfrak a,n}
  \xrightarrow{\ \sim\ } Z_{\mathfrak a,n}D_{\mathfrak a,L}
$$
satisfies, for every $(\mathfrak g,L)$-module $X$,
$$
\begin{aligned}
 Z_{\mathfrak k,n}(v_X)\circ \beta_{n,D_{\mathfrak g,L}X}
   \circ U(\delta_{\mathfrak g,n,X})
 &=\delta_{\mathfrak k,n,VX}\circ D_{\mathfrak k,K}(\alpha_{n,X}^{-1})
   \circ u_{B_{\mathfrak g,n}X}.
\end{aligned}
$$

**Proof.** First consider the underived functors, omitting the index $n$. Under the adjunction for $\Gamma_{\mathfrak a}$ let $g_{\mathfrak a,X}$ be the transpose of $\delta_{\mathfrak a,X}$. Fix the decomposition of the compact coordinate coalgebra into finite-dimensional subcoalgebras used for both Bernstein functors. For each finite set $T$ of summands let $e_T$ be the corresponding local identity of the compact Hecke algebra. Write $w_{\mathfrak a,T}(x)$ for the class of $e_T\otimes x$ in the Bernstein module.

For $\eta\in D_{\mathfrak g,K}\mathcal B_{\mathfrak g}X$, put $\eta'=D_{\mathfrak k,K}(\alpha_X^{-1})u_{\mathcal B_{\mathfrak g}X}(\eta)$. By [evaluation on inducing generators](../ClassicalFPP/HermitianGeneratorEvaluation.lean), there are finite sets $T_1$ and $T_2$ such that for $T\supseteq T_1\cup T_2$ and every $x\in X$,
$$
\begin{aligned}
g_{\mathfrak g,X}(\eta)(x)
 &=\eta(w_{\mathfrak g,T}(x))\\
 &=\eta'(w_{\mathfrak k,T}(x))
 =g_{\mathfrak k,VX}(\eta')(x).
\end{aligned}
$$
The middle equality follows because $\alpha_X^{-1}$ carries the compact generator to the ambient generator and $u$ preserves evaluation. Since $v$ also preserves evaluation, the two transposes agree. The [adjunction identity](../ClassicalFPP/HermitianRestrictionSquare.lean) gives the assertion for the underived functors.

Choose a projective resolution $J_\bullet$ of $X$. Its restriction $VJ_\bullet$ is a projective resolution of $VX$. The two restricted Hermitian duals of these resolutions are injective resolutions of the respective duals. The map induced by $v$ in each degree commutes with the coaugmentations by naturality. Apply the [underived identity in every degree](../ClassicalFPP/HermitianRestrictionComplex.lean). Exactness of restriction and of restricted Hermitian duality identifies the resulting [maps on homology](../ClassicalFPP/HermitianInductionCompactRestriction.lean) with the displayed maps, by [naturality of the resolution comparisons](../ClassicalFPP/DerivedHermitianRestriction.lean). This proves the [proposition](../ClassicalFPP/CohomologicalHermitianLieComparison.lean). $\square$

## The corresponding Levi object

Write $H$ and $J$ for the algebraic pairs of the group and its Levi subgroup. Fix the lowest weight $\mu$ and its parameter $a=\lambda_a(\mu)$. In the proper-parabolic case let $Y$ be a simple object of $\mathrm{HC}(H)$. The relation `ClassicalFPP.ABPTV.Corresponds` on objects $W$ of $\mathrm{HC}(J)$ requires that $W$ be simple and that there exist a lowest weight $\xi$ of $W$, an infinitesimal-character parameter $\Lambda$ of $W$, and morphisms
$$
S \xrightarrow{i} R^s_{\mathfrak q}(W),\qquad S\xrightarrow{q}Y,
\qquad s=\dim(\mathfrak u\cap\mathfrak k),
$$
with $i$ monic and $q$ epic in the ambient category. The identities on the parameters are
$$
\mu=\xi+2\rho(\mathfrak u\cap\mathfrak p),\qquad
\lambda_a^L(\xi)=a-\rho(\mathfrak u)|_{\mathfrak t},\qquad
\chi_Y=\chi_{\Lambda+\rho(\mathfrak u)}.
$$
Translation by $2\rho(\mathfrak u\cap\mathfrak p)$ must carry the set of lowest weights of $W$ onto that of $Y$. For every lowest type of $W$ there must be an injection of its isotypic space into the corresponding isotypic space of $Y$ with image in $q(i^{-1}(\operatorname{im} b))$.

For the inducing object let $\gamma$ denote conjugation on the Levi algebra and $\sigma$ the corresponding conjugation on the algebraic compact Levi group. If the two actions are $\pi$ and $\rho$, an invariant Hermitian form $d$, conjugate-linear in its first argument, satisfies
$$
d(\pi(X)v,w)=-d(v,\pi(\gamma X)w),\qquad
d(\rho(\sigma k)v,\rho(k)w)=d(v,w).
$$
The condition `IsLeviForm` also requires nondegeneracy. Hermiticity and the simultaneous comparison of forms are conclusions of the theorem. Neither is imposed in `Corresponds`.

For the left derived functor, replace $R^s_{\mathfrak q}$ by $\mathcal L_{\mathfrak q,s}$ and $b$ by the [left compact bottom-layer morphism](../SharedGK/LeftBottomLayer.lean) in this definition. This gives [`CorrespondsLeft`](../SharedGK/LeftSelection.lean). The [comparison of bottom layers](../SharedGK/LeftCorrespondence.lean) and the [pullback of a selected quotient](../SharedGK/PrescribedPullback.lean) give a left realization with exactly the same image in $Y$.

## Multiplicities in a quotient by the radical

**Lemma.** Let $T$ be a projective object of the category of algebraic Harish–Chandra pair modules, let $d:A\to B$ be a morphism, and let $\operatorname{ev}_{T,B}:\operatorname{Hom}(T,B)\otimes T\to B$ denote evaluation. Then
$$
\operatorname{im}\operatorname{ev}_{T,B}\subseteq\operatorname{im}d
\quad\Longleftrightarrow\quad
d_*:\operatorname{Hom}(T,A)\to\operatorname{Hom}(T,B)
\text{ is surjective},
$$
where $d_*$ is postcomposition by $d$.

**Proof.** Suppose the inclusion holds. For every morphism $f:T\to B$ and every $t\in T$, the vector $f(t)=\operatorname{ev}_{T,B}(f\otimes t)$ belongs to $\operatorname{im}d$. Therefore $f$ factors through the inclusion $\operatorname{im}d\hookrightarrow B$. Projectivity lifts the resulting morphism $T\to\operatorname{im}d$ through the epimorphism $A\to\operatorname{im}d$. Conversely, if every $f$ lifts, then each $f(t)$ belongs to $\operatorname{im}d$, and pure tensors span the domain of evaluation. This proves the [equivalence](../ClassicalFPP/ProjectiveCompactEvaluation.lean). $\square$

**Lemma.** Let $\mathcal C$ be a preadditive category, let $T$ be projective, and write $u_*$ for postcomposition by a morphism $u$ on morphisms with domain $T$. Suppose that
$$
V_0 \xrightarrow{m} V_1 \xrightarrow{a} X
  \xleftarrow{i} S \xrightarrow{q} N
$$
are morphisms of $\mathcal C$, that $q$ is epic, that $m_*$ and $a_*$ are surjective, and that $i_*$ is injective. Let $E$ be a set with a distinguished element $0$ and let $f:E\to\operatorname{Hom}(T,V_0)$ be surjective with $f(0)=0$. Suppose that for every $\ell\in E$ and every $p:T\to S$,
$$
a m f(\ell)=i p \quad\text{and}\quad q p=0
\quad\Longrightarrow\quad \ell=0.
$$
Then $q_*:\operatorname{Hom}(T,S)\to\operatorname{Hom}(T,N)$ is bijective.

**Proof.** Projectivity of $T$ gives surjectivity. If $q p=0$, choose $\ell$ with $a m f(\ell)=i p$ by the three surjectivity assumptions. The implication gives $\ell=0$, whence $i p=0$. Injectivity of $i_*$ gives $p=0$. Since $q_*$ is additive, its kernel being zero proves [injectivity](../ClassicalFPP/ComparisonMultiplicityDescent.lean). $\square$

**Application.** In the [quotient by the radical](../ClassicalFPP/ComparisonRadicalQuotient.lean), restrict the morphisms to the compact pair and take $T$ to be a compact type of the prescribed shifted highest weight. Linear reductivity makes $T$ projective. Here $V_0$ is the compact induced module, $V_1$ and $X$ are the restrictions of the left and right induced modules, and $a$ is the comparison morphism. The map $m:V_0\to V_1$ is induced by inclusion of the compact inducing submodule. Let $i:S\hookrightarrow X$ denote the chosen submodule of the image of $a$, and let $q:S\to N$ be the quotient by the radical of the induced form on $S$. The [compact comparison](../ClassicalFPP/ComparisonBottomLayerMap.lean) makes both $m_*$ and $a_*$ bijective. Write $\mathfrak n$ for the opposite compact nilradical, $D_T=T/\mathfrak n T$ for its coinvariants, and $Z_{\mathrm{norm}}$ for the normalized inducing module. Let $E$ be the space of compact Levi intertwiners from $D_T$ to $\bigwedge^{\dim\mathfrak n}\mathfrak n\otimes Z_{\mathrm{norm}}$. The [compact multiplicity isomorphism](../ClassicalFPP/CompactBottomLayerLeviMultiplicity.lean) gives $f$. Let $s_T:D_T\to T$ be the [orthogonal section](../ClassicalFPP/CompactBottomLayerQuotientInvariant.lean) for a fixed positive invariant Hermitian form on $T$. The [tensor lift](../ClassicalFPP/ComparisonTensorLift.lean) gives a linear map $j:E\otimes D_T\to S$ with $qj$ injective. For $a m f(\ell)=i p$, compatibility of the bottom-layer maps gives
$$
i j(\ell\otimes t)=i p(s_T(t))\qquad(t\in D_T).
$$
Here $i$ is injective on vectors. Thus $q p=0$ implies $q j(\ell\otimes t)=0$ for every $t$, and hence $\ell\otimes t=0$. Evaluation gives $\ell(t)=0$ for every $t$. This proves the implication of the lemma and identifies the multiplicity spaces before and after passage to the quotient.

## Signatures on the multiplicity spaces

Let $I$ denote this common image. Suppose $U$ is a compact Levi type of highest weight $\xi+\Delta$ occurring in $W$ and $\mu+\Delta$ is compact dominant. Let $V$ be an ambient compact type of highest weight $\mu+\Delta$. For $D\subseteq Y$ write $M_D(V)$ for the subspace of $\operatorname{Hom}_K(V,Y)$ consisting of maps with image in $D$, and write $M_W(U)=\operatorname{Hom}_{K\cap L}(U,W)$. Fix an invariant nondegenerate Hermitian form $h$ on $Y$. Then $V$ occurs and one can choose an invariant nondegenerate Hermitian form $b$ on $W$, independent of the shift, such that
$$
\operatorname{in}(b_U;M_W(U))\leq
\operatorname{in}(h_V;M_I(V))\leq
\operatorname{in}(h_V;M_Y(V)).
$$
Here $b_U$ and $h_V$ are the [multiplicity forms](../SharedGK/HomMultiplicity.lean). The order is componentwise on the positive and negative indices. The [proof of equation (1)](../verification/README.md) evaluates the comparison pairing on a fixed nonzero vector of $U$ and its image in $V$. This gives a positive scalar multiple of the Levi multiplicity form, independently of the choice of positive forms on the two types.

## Statements and verification

In [HCObject](../AlgebraicFPP/HCObject.lean), the underlying object of a Harish–Chandra module $X$ is $X.\mathrm{obj}$. In particular, the map denoted by `inCoordinates` is the inclusion of the full subcategory. The compact and Lie algebra operators remain those of $X$. The [proper and full cases](../AlgebraicFPP/HCTheorem23.lean) give `ClassicalFPP.ABPTV.theorem23`. The [public statements](../AlgebraicFPP.lean) include the same theorem under the name `ClassicalFPP.theorem23`.

| Import | Mathematical content |
| --- | --- |
| `SharedGK` | The general category, resolutions, subquotients, character twists and normalized induction |
| `SharedGK.RealPoints` | The relation with smooth restrictions to a compact real form |
| `SharedGK.HCTheorem` | The selected constituent and the inducing object in the Harish–Chandra category |
| `SharedGK.Correspondence` | The proper-parabolic conclusion and both uniqueness assertions in the common categories |
| `SharedGK.GoodRange` | Identification of induction defined by resolutions with the right derived functor and the realization of a simple subquotient in the good range |
| `SharedGK.CanonicalBottomLayer` | The formulation on joint actions for the given pairs of complex points |
| `AlgebraicFPP` | Theorem 2.3 for arbitrary algebraic presentations, joint representations on the groups of complex points and objects of the Harish–Chandra subcategory |
| `AlgebraicFPP.Applications` | The larger collection of FPP applications, with the original designated external inputs |

For a proper parabolic, `ClassicalFPP.theorem23_left_multiplicities` gives Theorem 2.3 for left induction and `ClassicalFPP.theorem23_multiplicity_signature` gives equation (1) explicitly. The statements `ClassicalFPP.theorem23_left` and `ClassicalFPP.theorem23_harishChandra` give the isotypic formulation for left and right induction, respectively. For the full parabolic, use `ClassicalFPP.theorem23_harishChandra_full` and [`ClassicalFPP.theorem23_identity_multiplicities`](../SharedGK/MultiplicitySpaces.lean). In the proper case the Levi datum is unique up to isomorphism in the Harish–Chandra category. The selected constituent is unique up to isomorphism among all simple algebraic subquotients containing the prescribed type. One and the same Levi datum occurs in the assertion on Hermitian forms and in the assertion on signatures. The latter uses a single nonzero real scalar for all prescribed pairs of types.

Let $I$ be the bottom-layer image in the selected quotient. For each shifted pair of isotypic spaces $S$ in the Levi module and $T$ in the ambient module, write $\operatorname{in}(h,T)$ for the pair of positive and negative indices of the restricted form. The order on pairs is componentwise. For the same scalar $c$ the assertion gives
$$
\operatorname{in}(c b,S)\leq \operatorname{in}(h,T\cap I)\leq \operatorname{in}(h,T).
$$
Here $b$ and $h$ are the respective invariant forms. For a fixed ambient form, `ClassicalFPP.ABPTV.SignatureInclusion.normalized` gives a single nondegenerate invariant Levi form for which the embeddings are isometric. The first inequality follows by composing a positive or negative definite injection with the compact embedding into $T\cap I$. The second uses inclusion. This argument allows the restriction to $T\cap I$ to be degenerate. The identification with dimensions of orthogonal positive and negative summands is `ClassicalFPP.HermitianSignatureDecomposition.inertia_eq`.

For Lemmas 3.4 and 3.5, `ClassicalFPP.ABPTV.isCohomologicallyInduced_iff_hc` identifies the resolution condition in every degree with isomorphism in the algebraic category. If the induced object is simple, any simple subquotient is isomorphic to it. Together with strict positivity of the shifted coroot pairings, this gives `ClassicalFPP.ABPTV.goodRange_of_simple_subquotient`. A nonzero comparison to a simple object supplies the subquotient by `GK.IsSubquotient.of_nonzero`.

The occurrence of the ambient type and the signature inequalities with one fixed Levi form are combined on the isotypic subspaces in `ClassicalFPP.theorem23_left_signature` for left induction and `ClassicalFPP.theorem23_signature` for right induction. The corresponding statements for joint actions are `ClassicalFPP.theorem23_proper` and `ClassicalFPP.theorem23_full`. The assertion in all algebraic presentations is `ClassicalFPP.theorem23_algebraic`. The full-parabolic assertion in the common category also includes the natural isomorphisms of the two normalized functors with the identity in degree zero. The general theorem `ClassicalFPP.theorem23` fixes an algebraic presentation of the ambient pair and quantifies over the presentations of the restricted pair. The inducing object, both induction functors and the subquotient in this theorem belong to the categories of these pairs.

**Remark.** Suppose that the ambient coordinate algebra $A$ is of finite type over $\mathbb C$. For a proper parabolic let $B$ be the coordinate algebra of the compact Levi group. The restriction homomorphism $A\to B$ is surjective, so $B$ is of finite type as well. The reductivity and point-separation properties furnished by the Cartan data allow the two pairs to be constructed on the corresponding groups of complex points. The constructions are `ambientPresentation` and `restrictedPresentation`. More generally, given a presentation of the ambient pair, `leviGroupPresentation` realizes $B$ as a quotient of the coordinate algebra of that pair and constructs the restricted presentation. The general theorem requires an algebraic presentation because the axioms of an abstract Hopf algebra alone do not imply finite generation.

**Corollary (the full parabolic).** Let $H$ be any algebraic Harish–Chandra pair as above and let $F$ be either normalized induction functor in degree zero for the full parabolic. There is a natural isomorphism $e:F\to\mathrm{Id}$ such that for every object $Y$ and every compact type $\tau$, the map $e_Y$ identifies $F(Y)[\tau]$ with $Y[\tau]$. Here $Y[\tau]$ denotes the sum of the images of all compact intertwiners from $\tau$ to $Y$. For every sesquilinear form $h$ on $Y$ the positive and negative indices of $e_Y^*h$ on $F(Y)[\tau]$ equal those of $h$ on $Y[\tau]$.

**Proof.** Take the natural isomorphisms constructed above. Composition with $e_Y$ and its inverse gives inverse bijections of the spaces of intertwiners. Taking sums of their images proves the first assertion. The restrictions of $e_Y$ and its inverse then identify the definite subspaces for each sign, preserving their dimensions. This proves the second assertion. $\square$

The assertion is `ClassicalFPP.theorem23_identity` in [SharedGK.FullSignatures](../SharedGK/FullSignatures.lean). The [proper-parabolic assertion](../AlgebraicFPP.lean) uses [the compact morphism](../SharedGK/DirectBottomLayer.lean), [the equality of ranges](../SharedGK/BottomLayerEvaluation.lean) and [the selected quotient](../SharedGK/IntrinsicBottomLayer.lean).

## Sources and verification

The [pair actions](../vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/PairActions.lean) and the [Serre subcategory](../vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Serre.lean) are imported in [SharedGK.Representations](../SharedGK/Representations.lean). The [equivalence with comodules](../vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Comodules.lean) supplies the compact coaction. The [private ABPTV sources](../vendor/ABPTV/) are included unchanged. The [inventory](../vendor/ABPTV/SOURCES.json) specifies their digests.

The default target `AlgebraicFPP` checks Theorem 2.3 and all its prerequisites. From the `lean` directory, use `lake build` or `lake build AlgebraicFPP`. The wider `ClassicalFPP` target includes sections whose migration to the shared definitions is in progress. The present verification covers the statements and dependencies listed below. Run `python verification/check.py` to check the source digests, build the supplementary statements as well and inspect the axioms of the named declarations. The command `python verification/check.py --replay` also checks the proofs of the selected statements and their dependencies again in the kernel. The [verification record](../verification/README.md) gives the axioms and the transitive dependencies of each formulation.
