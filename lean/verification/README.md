# Theorem 2.3. Lowest types and bottom-layer signatures

[Statement in the paper](../../paper/FPP_Classical_Revised.tex#L169) · [Proof](../../docs/knowledge/nodes/ClassicalFPP.Section02/result_2_3.md) · [Algebraic cohomological induction](../COHOMOLOGICAL_INDUCTION.md)

## The proper parabolic

**Notation.** Let $X$ be a simple Harish–Chandra module for $(\mathfrak g,K)$. Fix a lowest $K$-type $\delta$ of highest weight $\mu$. Choose a compatible positive system for which $\mu+2\rho_c$ is dominant. Write $a=\lambda_a(\mu)$ for the orthogonal projection of $\mu+2\rho_c-\rho$ onto the chosen closed positive chamber. Here $\rho_c$ and $\rho$ are the compact and full half-sums of positive roots. Let $\mathfrak q_a$ be the parabolic defined by $a$ and let $\mathfrak q=\mathfrak l+\mathfrak u$ be a proper $\theta$-stable parabolic containing $\mathfrak q_a$, with Levi subgroup $L$. Put $s=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$, where $\mathfrak k$ and $\mathfrak p$ are respectively the $+1$ and $-1$ eigenspaces of $\theta$.

The [Cartan hypotheses](../ClassicalFPP/ExternalBottomLayer.lean) specify the compatible Cartan subalgebras, positive systems, grading element, invariant form and real adjoint action. The real Lie algebra is finite-dimensional and semisimple, and the complexified Killing form is nondegenerate. The two compact algebraic groups are connected and their complex points separate regular functions. The categorical formulation assumes that the ambient complexified coordinate algebra is of finite type. The compact Levi group is $K\cap L$. Write $R^s_{\mathfrak q}$ for the [normalized right cohomological induction functor](../COHOMOLOGICAL_INDUCTION.md) in degree $s$.

**Definition.** Write $\mathfrak t$ for the compact Cartan subalgebra. Put $\rho_{\mathfrak u}=\frac12\sum_{\alpha\in\Delta(\mathfrak u)}\alpha$ and let $\nu$ be the weight of $\det(\mathfrak u\cap\mathfrak p)$ on $\mathfrak t$. Thus $\nu(T)=\operatorname{tr}(\operatorname{ad}(T)|_{\mathfrak u\cap\mathfrak p})$ for $T\in\mathfrak t$. In the notation of the paper $\nu=2\rho(\mathfrak u\cap\mathfrak p)$. Define $\lambda_a^L$ by the same chamber projection as $\lambda_a$, using the Levi positive systems.

A simple Harish–Chandra module $Z$ for $(\mathfrak l,K\cap L)$ [corresponds](../SharedGK/InducingObject.lean) to $(X,\mu,a)$ if there exist a lowest Levi weight $\xi$, an infinitesimal character parameter $\Lambda_Z$ of $Z$ and a subquotient diagram
$$
M=R^s_{\mathfrak q}(Z)\ \xleftarrow{\ i\ }\ S\ \xrightarrow{\ p\ }\ X,
\qquad i\text{ injective},\quad p\text{ surjective},
$$
with the following properties.

1. The [weight and character identities](../SharedGK/LeviWeights.lean) hold. One has $\lambda_a^L(\xi)=a-\rho_{\mathfrak u}|_{\mathfrak t}$ and $\mu=\xi+\nu$, and the infinitesimal character of $X$ is represented by $\Lambda_Z+\rho_{\mathfrak u}$.
2. Let $b_Z$ denote the [compact bottom-layer morphism](../SharedGK/DirectBottomLayer.lean) and put $I=p(i^{-1}(\operatorname{im} b_Z))$. For each lowest Levi type of highest weight $\eta$ there is a lowest ambient type of highest weight $\eta+\nu$, with a linear injection from the Levi isotypic subspace into the intersection of the ambient isotypic subspace with $I$. Conversely, every highest weight of a lowest ambient type has this form.

**Theorem.** Under the preceding hypotheses there exists a unique corresponding $Z$ up to isomorphism. The module $X$ is, up to isomorphism, the unique simple subquotient of $M$ containing $\delta$. The modules $X$ and $Z$ are Hermitian simultaneously.

The diagram can be chosen so that the following assertion holds. Fix a nondegenerate invariant Hermitian form $h$ on $X$. A single nondegenerate invariant Hermitian form $b$ on $Z$ can be chosen for all the following inequalities. Let $U$ be the isotypic subspace of any occurring Levi type of highest weight $\xi+\Delta$ for which $\mu+\Delta$ is compact dominant. Then the ambient type of highest weight $\mu+\Delta$ occurs and its isotypic subspace $T$ satisfies
$$
\operatorname{in}(b,U)\ \leq\ \operatorname{in}(h,T\cap I)\ \leq\ \operatorname{in}(h,T).
$$
Here $\operatorname{in}$ is the pair of positive and negative indices, ordered componentwise.

**Proof.** The [categorical assertion](../AlgebraicFPP.lean) is `ClassicalFPP.theorem23_harishChandra`. Its conclusion [`Selected`](../SharedGK/Correspondence.lean) includes both uniqueness assertions and the comparison of the invariant forms up to one real nonzero scalar. Applying [`SignatureInclusion.normalized`](../SharedGK/NormalizedForms.lean) gives the form $b$ above. The existence of the corresponding ambient type and the isometric embeddings for this same form are combined in [`ClassicalFPP.theorem23_signature`](../AlgebraicFPP.lean). Sending a definite subspace of $U$ through the resulting isometry gives the first inequality. The inclusion $T\cap I\subseteq T$ gives the second. No nondegeneracy of the restriction to $T\cap I$ is required. $\square$

## The full parabolic

**Proposition.** For every algebraic Harish–Chandra pair in the stated universe, both normalized induction functors for the full parabolic are naturally isomorphic in degree zero to the identity. The isomorphisms identify every compact isotypic subspace and preserve both indices on pulling a form back. The higher inductions vanish.

**Proof.** The degree-zero isomorphisms and the restriction of the forms are [`ClassicalFPP.theorem23_identity`](../SharedGK/FullSignatures.lean). The positive-degree assertion follows from [exactness for the fixed compact group](../SharedGK/FixedCompactGroup.lean). $\square$

## Verification

On 2026-12-26, Lean 4.33.0 accepted all 1422 FPP files in the dependencies of `AlgebraicFPP` with 279 modules from the private ABPTV sources. The verification concerns Theorem 2.3 and the specified supporting results. It makes no claim about completion of the other sections.

* The 1422 FPP files contain 6059 explicitly named theorem and lemma statements. All passed. Each name was matched to a theorem in the corresponding compiled file, with repetitions counted separately. This count includes auxiliary results outside the proof of the final statement.
* The [axiom check](Theorem23.lean) covers 97 declarations. For all seven principal declarations the only axioms are `propext`, `Classical.choice` and `Quot.sound`. [Output](Axioms.log)
* The separate [kernel verification](Replay.log) checked the dependencies of 111 declarations, starting with the external libraries and no preloaded ABPTV or FPP results. This comprises 18607 distinct declarations, including 15576 theorems, in 1373 modules. The log records 18624 entries by module because 17 occurrences repeat a name already present in another module. The seven principal declarations alone use 18166 declarations, including 15243 theorems. Shared dependencies are counted once in each total. These totals include automatically generated lemmas and the ABPTV results used by the proofs.
* The dependency calculation for the 39 basic results, the two normalized functors specialized to FPP, and the 21 bottom-layer and identity results uses the ABPTV category directly. It includes Lie induction and coinduction, Zuckerman, Bernstein, their adjunctions, both kinds of resolutions and the derived functors. The 4 comparison results identify the direct morphisms with the coefficient calculations. These calculations enter the proof of the proper case.

The [verification record](Theorem23.json) lists the precise declarations, dependencies and digests. The [ABPTV inventory](../vendor/ABPTV/SOURCES.json) includes the additional sources required by the wider FPP project.

From the `lean` directory, `python verification/check.py` verifies the digests, builds the named targets and checks the axioms. Use `--sources-only` to compare the files, or `--no-build` to use existing compiled modules. The option `--replay` repeats the independent [kernel verification](Replay.lean) in the indicated [order of imports](ReplayModules.tsv). It may be combined with `--no-build`.
