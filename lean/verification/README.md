# Theorem 2.3. Lowest types and bottom-layer signatures

Theorem 2.3 and equation (1), §§2.1–2.2, pp. 3–4 of the 70-page manuscript. [Proof](../../docs/knowledge/paper/02.md) · [Algebraic cohomological induction](../CohomologicalInduction.md)

## The proper parabolic

**Notation.** Let $X$ be a simple Harish–Chandra module for $(\mathfrak g,K)$. Fix a lowest $K$-type $\delta$ of highest weight $\mu$. Choose a compatible positive system for which $\mu+2\rho_c$ is dominant. Write $a=\lambda_a(\mu)$ for the orthogonal projection of $\mu+2\rho_c-\rho$ onto the chosen closed positive chamber. Here $\rho_c$ and $\rho$ are the compact and full half-sums of positive roots. Let $\mathfrak q_a$ be the parabolic defined by $a$ and let $\mathfrak q=\mathfrak l+\mathfrak u$ be a proper $\theta$-stable parabolic containing $\mathfrak q_a$, with Levi subgroup $L$. Put $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$, where $\mathfrak k$ and $\mathfrak p$ are respectively the $+1$ and $-1$ eigenspaces of $\theta$.

The [Cartan hypotheses](../ClassicalFPP/CompactBottomCartan.lean) specify the compatible Cartan subalgebras, positive systems, grading element, invariant form and real adjoint action. The real Lie algebra is finite-dimensional and semisimple, and the complexified Killing form is nondegenerate. The two compact algebraic groups are connected and their complex points separate regular functions. The categorical formulation assumes that the ambient complexified coordinate algebra is of finite type. The compact Levi group is $K\cap L$. Write $\mathcal L_{\mathfrak q,S}$ for the [normalized left cohomological induction functor](../CohomologicalInduction.md) in degree $S$.

**Definition.** Write $\mathfrak t$ for the compact Cartan subalgebra. Put $\rho_{\mathfrak u}=\frac12\sum_{\alpha\in\Delta(\mathfrak u)}\alpha$ and let $\nu$ be the weight of $\det(\mathfrak u\cap\mathfrak p)$ on $\mathfrak t$. Thus $\nu(T)=\operatorname{tr}(\operatorname{ad}(T)|_{\mathfrak u\cap\mathfrak p})$ for $T\in\mathfrak t$. In the notation of the paper $\nu=2\rho(\mathfrak u\cap\mathfrak p)$. Define $\lambda_a^L$ by the same chamber projection as $\lambda_a$, using the Levi positive systems.

A simple Harish–Chandra module $Z$ for $(\mathfrak l,K\cap L)$ [corresponds](../SharedGK/BottomLayer/LeftSelection.lean) to $(X,\mu,a)$ if there exist a lowest Levi weight $\xi$, an infinitesimal character parameter $\Lambda_Z$ of $Z$ and a subquotient diagram
$$
M=\mathcal L_{\mathfrak q,S}(Z)\ \xleftarrow{\ i\ }\ N\ \xrightarrow{\ p\ }\ X,
\qquad i\text{ injective},\quad p\text{ surjective},
$$
with the following properties.

1. The [weight and character identities](../SharedGK/LowestTypes/LeviWeights.lean) hold. One has $\lambda_a^L(\xi)=a-\rho_{\mathfrak u}|_{\mathfrak t}$ and $\mu=\xi+\nu$, and the infinitesimal character of $X$ is represented by $\Lambda_Z+\rho_{\mathfrak u}$.
2. Let $b_Z$ denote the [compact bottom-layer morphism](../SharedGK/BottomLayer/LeftBottomLayer.lean) and put $I=p(i^{-1}(\operatorname{im} b_Z))$. For each lowest Levi type of highest weight $\eta$ there is a lowest ambient type of highest weight $\eta+\nu$, with a linear injection from the Levi isotypic subspace into the intersection of the ambient isotypic subspace with $I$. Conversely, every highest weight of a lowest ambient type has this form.

**Definition.** For a finite-dimensional simple compact type $V$ and a module $Y$ for the same compact group $H$, put
$$
M_Y(V)=\operatorname{Hom}_H(V,Y),\qquad
M_{Y,I}(V)=\{f\in M_Y(V):f(V)\subseteq I\}
$$
for each subspace $I\subseteq Y$. Fix a positive definite invariant Hermitian form $a_V$ on $V$. The [multiplicity form](../SharedGK/MultiplicitySpaces/MultiplicitySignatures.lean) of an invariant Hermitian form $h$ on $Y$ is the form $h_V$ determined by
$$
h(f(v),g(w))=h_V(f,g)\,a_V(v,w).
$$
Schur's lemma gives the factorization. Equivalently, $h_V(f,g)$ is the trace of the operator representing the form on the left relative to $a_V$, divided by $\dim V$. See [the trace formula](../SharedGK/MultiplicitySpaces/HomMultiplicity.lean) and [the identification with compact intertwiners](../SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean).

Write $\operatorname{in}(h_V;D)$ for the ordered pair of maximal dimensions of a positive definite and a negative definite subspace of $D\subseteq M_Y(V)$. The order on these pairs is componentwise. Each index is [independent of the choice of $a_V$](../SharedGK/MultiplicitySpaces/MultiplicityNormalization.lean), since a change of $a_V$ rescales $h_V$ by a positive real number. For a Harish–Chandra module and a nondegenerate invariant form, [the two indices on the full space sum to $\dim M_Y(V)$](../SharedGK/MultiplicitySpaces/MultiplicityDimension.lean). For a type of highest weight $\lambda$, denote these indices by $p_Y(\lambda)$ and $q_Y(\lambda)$.

**Theorem.** Under the preceding hypotheses there exists a corresponding $Z$, unique up to isomorphism. The module $X$ is, up to isomorphism, the unique simple subquotient of $\mathcal L_{\mathfrak q,S}(Z)$ containing $\delta$. In particular $\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)$ is a lowest type of $Z$. The lowest types correspond as above. The modules $X$ and $Z$ are Hermitian simultaneously.

One may choose the diagram before choosing any Hermitian form. For every nondegenerate invariant Hermitian form $h$ on $X$ there is a nondegenerate invariant Hermitian form $b$ on $Z$ with the following property. Let $U$ be an occurring $K\cap L$-type of highest weight $\xi+\Delta$ such that $\mu+\Delta$ is $K$-dominant. A $K$-type $V$ of highest weight $\mu+\Delta$ occurs in $X$, and for every such $V$,
$$
\operatorname{in}(b_U;M_Z(U))
 \ \leq\ \operatorname{in}(h_V;M_{X,I}(V))
 \ \leq\ \operatorname{in}(h_V;M_X(V)).
$$
Thus with a single normalization, including $\Delta=0$, one obtains
$$
p_X(\mu+\Delta)\ge p_Z(\xi+\Delta),\qquad
q_X(\mu+\Delta)\ge q_Z(\xi+\Delta). \tag{1}
$$

**Proof.** Apply [the lowest-type correspondence for right induction](../SharedGK/LowestTypes/HCTheorem.lean). The [comparison of the two induction functors](../SharedGK/BottomLayer/LeftCorrespondence.lean) is an isomorphism on the prescribed compact multiplicity spaces. Its restriction to the compact bottom layers identifies their images. The [pullback of the subquotient diagram](../SharedGK/BottomLayer/PrescribedPullback.lean) therefore gives a realization for left induction with precisely the same subspace $I$ of $X$. The [selection argument](../SharedGK/BottomLayer/LeftSelection.lean) gives uniqueness of the constituent. The [left correspondence](../SharedGK/MultiplicitySpaces/LeftMultiplicitySignatures.lean) also gives uniqueness of $Z$, the weight identities and preservation of Hermiticity.

Fix $h$. The [normalization of the comparison pairing](../AlgebraicFPP/HCMultiplicitySignatures.lean) determines one form $b$ before $U$ and $V$ are chosen. For each such pair of types the [bottom-layer pairing](../AlgebraicFPP/HCMultiplicityPairing.lean) gives a linear injection $i_0:U\to V$, a linear map $j:M_Z(U)\to M_{X,I}(V)$ and a scalar $c>0$ satisfying
$$
h((jf)(i_0v),(jg)(i_0w))=c\, b(f(v),g(w)).
$$
Indeed, [untwisting the type and the coefficient simultaneously](../AlgebraicFPP/HCLeviMultiplicityTransfer.lean) identifies their evaluation pairing. A section of the compact coinvariant quotient gives $i_0$. A [linear section on the space of intertwiners](../SharedGK/MultiplicitySpaces/MultiplicityLifts.lean) gives $j$. The scalar is the dimension of the compact coinvariant quotient of $V$ divided by $\dim V$.

Choose $v\ne0$ in $U$ and set $w=v$. The factorization of each Hermitian form yields
$$
h_V(jf,jg)=c\,\frac{a_U(v,v)}{a_V(i_0v,i_0v)}\,b_U(f,g).
$$
The scalar is positive. On each subspace on which $b_U$ is positive or negative definite, $j$ is consequently injective and preserves the sign. This proves the first inequality. The inclusion $M_{X,I}(V)\subseteq M_X(V)$ proves the second. This argument also applies when the restriction of $h_V$ to $M_{X,I}(V)$ is degenerate. $\square$

The complete statement is `ClassicalFPP.theorem23_left_multiplicities` in [AlgebraicFPP](../AlgebraicFPP.lean). The declaration `ClassicalFPP.theorem23_multiplicity_signature` displays the comparison on intertwiner spaces. The companion `ClassicalFPP.theorem23_left_signature` gives the comparison on isotypic subspaces.

**Corollary.** Let $Y$ carry an invariant Hermitian form $h$ and let $V$ be a simple compact type of finite multiplicity in $Y$. If $h_V$ is nondegenerate, the two indices on the isotypic component $Y[V]$ are
$$
\operatorname{in}(h;Y[V])=(\dim V)\operatorname{in}(h_V;M_Y(V)).
$$
**Proof.** The evaluation pairing is the tensor product of $a_V$ with $h_V$. An orthonormal basis for $a_V$ gives $\dim V$ mutually orthogonal copies of the latter. The [dimension argument](../SharedGK/MultiplicitySpaces/MultiplicityIsotypic.lean) gives the displayed formula. $\square$

In particular, comparison of the unscaled isotypic indices alone would leave a dimension factor on each side of (1).

## The full parabolic

**Proposition.** For every algebraic Harish–Chandra pair in the stated universe, both normalized induction functors for the full parabolic are naturally isomorphic in degree zero to the identity. The isomorphisms identify every compact isotypic subspace and preserve both indices on pulling a form back. Postcomposition identifies the multiplicity spaces. Under this identification, each multiplicity form pulls back to a multiplicity form with the same two indices. The higher inductions vanish.

**Proof.** The degree-zero isomorphisms and the restriction of the forms are [`ClassicalFPP.theorem23_identity`](../SharedGK/FullParabolic/FullSignatures.lean). For the statement on multiplicity spaces, apply [ClassicalFPP.theorem23_identity_multiplicities](../SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean) to the factorization of the form. The positive-degree assertion follows from [exactness for the fixed compact group](../SharedGK/FullParabolic/FixedCompactGroup.lean). $\square$

**Remark on the algebraic hypotheses.** A presentation of the chosen coordinates is a Harish–Chandra pair together with an identification of its coordinate algebra, tangent map and adjoint action with the specified data. The [general statement](../AlgebraicFPP/HCBottomLayer.lean) and `theorem23_algebraic` apply to every such presentation. Both statements use the category of the given pair. For the finite-type algebraic cases of [Theorem 2.3](../AlgebraicFPP.lean), the ambient group and the compact Levi group are constructed from the coordinate algebras. In particular, these cases require no additional choice of a presentation. An arbitrary Hopf algebra need not be of finite type, so the general statement makes no assertion for a system of coordinates that admits no algebraic presentation.

## Applications of the ABPTV results

The [category of algebraic pair modules](../../docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/00_prerequisites/abelian_pair_modules.md) is the ABPTV category. The [forgetful functor](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Exact.lean#L30-L52) is faithful and exact. Consequently the [kernel and cokernel arguments](../ClassicalFPP/PairKernels.lean) may be made on the underlying vector spaces. Every morphism is [linear over the universal enveloping algebra](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Hom.lean#L63).

Let $X$ be an admissible algebraic $(\mathfrak g,K)$-module. For every finite-dimensional rational $K$-module $T$, the space $\operatorname{Hom}_K(T,X)$ is [finite-dimensional](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/KTypes/FiniteMultiplicity.lean#L45-L48), even when $T$ is reducible. This gives finiteness of both the [multiplicity space](../SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean) and the [image of the evaluation map](../SharedGK/HermitianForms/SignatureIndices.lean). If $X$ is irreducible, [Schur's lemma](../../docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/00_prerequisites/admissible_schur.md) applies without a connectedness assumption. For the [infinitesimal character](../AlgebraicFPP/HCConnectedHarishChandraCharacter.lean), algebraic connectedness and separation of regular functions by complex points ensure that central operators commute with $K$. This is the hypothesis of the [ABPTV theorem on the center](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/HarishChandraCenter.lean#L84-L93).

The supplementary [multiplicity-one argument](../../docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/00_prerequisites/algebraic_hc_subquotients.md) reduces uniqueness of an irreducible subquotient containing a fixed $K$-type to [uniqueness for two simple quotients](https://github.com/kdwong/ABPTV/blob/5dae81da3d5ca64d7cf927f01b52eef40c8bf350/lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/SimpleQuotients.lean#L62-L71). The proof of Theorem 2.3 retains the more general argument for the prescribed multiplicity.

All eleven formulations of Theorem 2.3 use the same [general theorem](../AlgebraicFPP/HCTheorem23.lean). Its proof uses the ABPTV results on exactness, linearity over $U(\mathfrak g)$, admissibility of subquotients, finiteness of intertwining spaces, Schur’s lemma and the action of the center. The [dependency record](Theorem23.json) specifies the nine ABPTV declarations involved. The uniqueness theorem for simple quotients occurs only in the supplementary results.

## Verification

The default target `AlgebraicFPP` proves Theorem 2.3. The record below covers this target and the supplementary results listed in [Theorem23.lean](Theorem23.lean). Other sections of the paper lie outside this verification.

Lean 4.33.0 verifies 1575 FPP files and 279 ABPTV files for the target `AlgebraicFPP`. Including the supplementary results and the statement of Theorem 1.1, the totals are 1624 FPP files and 281 ABPTV files.

The check of 2026-12-29 uses the [reorganized cohomological induction library](https://github.com/kdwong/FPP-Level-p/commit/6e137b4ded98cbaee332552193ad7ace2230d772). Lean checked the 20 revised FPP files, 243 related files including the eleven principal statements, and the five additional ABPTV files required by the proofs. The other files retain their previously verified sources and compiled results. The 1,405 existing public declarations in the 263 FPP files retain their types after normalization of universe levels and renaming of automatically generated implicit arguments. Lean also verified equality with the former constructions of the kernel, the cokernel and the induced map of modules over the universal enveloping algebra.

* The 1624 FPP files contain 6494 explicitly named theorem and lemma statements. All passed. Each name was matched to a theorem in the corresponding compiled file, with repetitions counted separately. This count includes auxiliary results outside the proof of the final statement.
* The [identities of definitions](Theorem23.lean) hold by reflexivity. The notation `Representations P` in [the coordinate formulas](../SharedGK/Modules/Basic.lean) denotes the ABPTV category of the specified pair. The predicates for compatibility and for Harish–Chandra modules are the ABPTV predicates, and the object defined by a coaction and a Lie algebra action is the object given by `Langlands.HarishChandra.ofActions`. For every Harish–Chandra module $Z$, [`inCoordinates R Z`](../AlgebraicFPP/HCObject.lean) is the underlying object `Z.obj` of this same category.
* The [axiom check](Theorem23.lean) covers 252 declarations. It includes both [the general theorem](../AlgebraicFPP/HCTheorem23.lean) and its [eleven public formulations](../AlgebraicFPP.lean). For all eleven principal declarations the only axioms are `propext`, `Classical.choice` and `Quot.sound`. [Output](Axioms.log)
* The [directory of cohomological induction](../CohomologicalInduction.md#results-and-proofs) links to 474 distinct declarations. These include all 359 public lemmas and theorems in the [17 proof folders](../SharedGK/README.md). The [record](Theorem23.json) identifies each declaration by name, source file and line.
* Independent kernel verification of all 613 declarations is in progress. The [existing log](Replay.log) belongs to the [previous verification](https://github.com/kdwong/FPP-Level-p/commit/6e137b4ded98cbaee332552193ad7ace2230d772). The new list of declarations is in [the verification record](Theorem23.json).
* The dependency calculation covers the complete proofs of each of the eleven statements, including the arguments for existence, uniqueness, lowest types, Hermitian forms and signatures. Each proof uses the ABPTV definition. No proof depends on a second category of joint modules or an equivalence with such a category.
* The 40 foundational declarations cover the four adjoints, resolutions and derived functors. The 67 bottom-layer and identity declarations and 47 comparison declarations use these constructions. Compact coactions are computed from the given rational actions by the ABPTV equivalence for representations of the compact group.

The supplementary checks include sixteen consequences in the shared category. These cover the selected subquotient, lowest types, nilradical cohomology, multiplicities, uniqueness, and Hermiticity. Five further [Section 3 applications](../AlgebraicFPP/HCSectionThree.lean) retain the hypothesis that good-range induction is irreducible. This hypothesis is absent from Theorem 2.3.

The three additional ABPTV files on finite multiplicities, Schur’s lemma and the center are taken from [revision 5dae81da](https://github.com/kdwong/ABPTV/commit/5dae81da3d5ca64d7cf927f01b52eef40c8bf350). Only two import paths have been adjusted to the layout of the included library. The source check restores the upstream import names and verifies each complete file against its upstream digest.

The [verification record](Theorem23.json) lists the precise declarations, dependencies and digests. The [ABPTV inventory](../vendor/ABPTV/SOURCES.json) includes the additional sources required by the wider FPP project.

From the `lean` directory, `python verification/check.py` verifies the digests, builds the named targets and checks the axioms. Use `--sources-only` to compare the files, or `--no-build` to use existing compiled modules. The option `--replay` repeats the independent [kernel verification](Replay.lean) in the indicated [order of imports](ReplayModules.tsv). It checks the common proof and the dependencies of each of the eleven statements separately, requires the shared Harish–Chandra definitions in each, and rejects the former category and the equivalence with it. It may be combined with `--no-build`.
