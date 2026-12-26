# Algebraic cohomological induction

## Definitions

Let $H$ be a Harish–Chandra pair with complex algebraic group $K$ and complex Lie algebra $\mathfrak g$. The definitions of `HarishChandraPair`, `IsGKModule` and `IsHarishChandraModule` are those of `LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules`. All multiplicities refer to the full group, including its group of components.

Write $H=(\mathfrak g,K)$. We use ABPTV's abelian category `Langlands.HarishChandra.GK H` and its full Serre subcategory `Langlands.HarishChandra.HC H`. An object of the first category consists of a rational $K$-action and a complex Lie algebra action satisfying the adjoint and differential compatibility relations. A morphism is a complex-linear map intertwining both actions. The second category imposes finite generation over $U(\mathfrak g)$ and finiteness of all compact multiplicities. The equivalence `GK.isHC_iff` identifies this condition with `IsHarishChandraModule` for the two actions of the given object. Simplicity and subquotients in the ambient category agree with the corresponding notions for the joint action. Simplicity of an object of the Serre subcategory can be tested in the ambient category.

The equivalence `Langlands.HarishChandra.comoduleEquivalence` identifies rational $K$-representations with comodules over $\mathbb C[K]$. In particular each object $X$ has a unique compact coaction inducing its prescribed $K$-action. A morphism in `GK H` intertwines these coactions. The constructions below take place in the category of joint actions. For a pair in the first universe, the injective presentations allow arbitrary module universes. The projective presentations and the derived induction functors here use modules in the first universe.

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

In particular, a pullback for which the infinitesimal inclusion acquires a nonzero kernel cannot define such a pair. The coefficient identities for these data are statements about the two linear actions. The schematic case of `GKCoordinates.Realization` requires a proof that no algebraic presentation exists. When a presentation exists, the compatibility and finiteness predicates are the given `IsGKModule` and `IsHarishChandraModule`, expressed using evaluation of the coaction. The comparison with coefficient calculations uses `GKModule.presentation`. The four adjoints and the injective and projective resolutions in `SharedGK` are defined on the joint actions independently of this comparison.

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

## Statements and verification

| Import | Mathematical content |
| --- | --- |
| `SharedGK` | The general category, resolutions, subquotients, character twists and normalized induction |
| `SharedGK.RealPoints` | The relation with smooth restrictions to a compact real form |
| `SharedGK.HCTheorem` | Evaluation of the coordinate datum in the Harish–Chandra category |
| `SharedGK.Correspondence` | The proper-parabolic conclusion and both uniqueness assertions in the common categories |
| `SharedGK.GoodRange` | Identification of induction defined by resolutions with the right derived functor and the realization of a simple subquotient in the good range |
| `SharedGK.CanonicalBottomLayer` | The formulation on joint actions for the given pairs of complex points |
| `AlgebraicFPP` | Theorem 2.3 in coordinates, in arbitrary algebraic presentations, and on the groups of complex points |
| `AlgebraicFPP.Applications` | The larger collection of FPP applications, with the original designated external inputs |

The principal statements are `ClassicalFPP.theorem23_harishChandra` for a proper parabolic and `ClassicalFPP.theorem23_harishChandra_full` for the full parabolic. In the proper case the Levi datum is unique up to isomorphism in the Harish–Chandra category. The selected constituent is unique up to isomorphism among all simple algebraic subquotients containing the prescribed type. One and the same Levi datum occurs in the assertion on Hermitian forms and in the assertion on signatures. The latter uses a single nonzero real scalar for all prescribed pairs of types.

Let $I$ be the bottom-layer image in the selected quotient. For each shifted pair of isotypic spaces $S$ in the Levi module and $T$ in the ambient module, write $\operatorname{in}(h,T)$ for the pair of positive and negative indices of the restricted form. The order on pairs is componentwise. For the same scalar $c$ the assertion gives
$$
\operatorname{in}(c b,S)\leq \operatorname{in}(h,T\cap I)\leq \operatorname{in}(h,T).
$$
Here $b$ and $h$ are the respective invariant forms. For a fixed ambient form, `ClassicalFPP.ABPTV.SignatureInclusion.normalized` gives a single nondegenerate invariant Levi form for which the embeddings are isometric. The first inequality follows by composing a positive or negative definite injection with the compact embedding into $T\cap I$. The second uses inclusion. This argument allows the restriction to $T\cap I$ to be degenerate. The identification with dimensions of orthogonal positive and negative summands is `ClassicalFPP.HermitianSignatureDecomposition.inertia_eq`.

For Lemmas 3.4 and 3.5, `ClassicalFPP.ABPTV.isCohomologicallyInduced_iff_hc` identifies the resolution condition in every degree with isomorphism in the algebraic category. If the induced object is simple, any simple subquotient is isomorphic to it. Together with strict positivity of the shifted coroot pairings, this gives `ClassicalFPP.ABPTV.goodRange_of_simple_subquotient`. A nonzero comparison to a simple object supplies the subquotient by `GK.IsSubquotient.of_nonzero`.

The occurrence of the ambient type and the signature inequalities with one fixed Levi form are combined in `ClassicalFPP.theorem23_signature`. The corresponding statements for joint actions are `ClassicalFPP.theorem23_proper` and `ClassicalFPP.theorem23_full`. The assertion in all algebraic presentations is `ClassicalFPP.theorem23_algebraic`. The full-parabolic assertion in the common category also includes the natural isomorphisms of the two normalized functors with the identity in degree zero. The coordinate proof is `ClassicalFPP.theorem23`.

**Corollary (the full parabolic).** Let $H$ be any algebraic Harish–Chandra pair as above and let $F$ be either normalized induction functor in degree zero for the full parabolic. There is a natural isomorphism $e:F\to\mathrm{Id}$ such that for every object $Y$ and every compact type $\tau$, the map $e_Y$ identifies $F(Y)[\tau]$ with $Y[\tau]$. Here $Y[\tau]$ denotes the sum of the images of all compact intertwiners from $\tau$ to $Y$. For every sesquilinear form $h$ on $Y$ the positive and negative indices of $e_Y^*h$ on $F(Y)[\tau]$ equal those of $h$ on $Y[\tau]$.

**Proof.** Take the natural isomorphisms constructed above. Composition with $e_Y$ and its inverse gives inverse bijections of the spaces of intertwiners. Taking sums of their images proves the first assertion. The restrictions of $e_Y$ and its inverse then identify the definite subspaces for each sign, preserving their dimensions. This proves the second assertion. $\square$

The assertion is `ClassicalFPP.theorem23_identity` in [SharedGK.FullSignatures](SharedGK/FullSignatures.lean). The [proper-parabolic assertion](AlgebraicFPP.lean) uses [the compact morphism](SharedGK/DirectBottomLayer.lean), [the equality of ranges](SharedGK/BottomLayerEvaluation.lean) and [the selected quotient](SharedGK/IntrinsicBottomLayer.lean).

## Sources and verification

The common library is the private ABPTV version used in this proof. Its required source files are included unchanged in [vendor/ABPTV](vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra.lean). The [source inventory](vendor/ABPTV/SOURCES.json) specifies their digests. From the `lean` directory, `lake build AlgebraicFPP` checks the dependency closure of Theorem 2.3. For the additional comparisons with real points and automorphisms, also run `lake build SharedGK.RealPoints ClassicalFPP.HarishChandraAutomorphism SharedGK.GoodRange`. The public statements and their axioms can be inspected with `lake env lean --trust=0 verification/Theorem23.lean`. The [verification record](verification/README.md) distinguishes the algebraic proof from the earlier coefficient calculations.
