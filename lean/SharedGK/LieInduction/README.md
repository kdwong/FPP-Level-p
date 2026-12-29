# Lie induction and rational coinduction

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. Write
$\mathrm{GK}(H)$ for the [ambient category](../Modules/README.md).
A [stable subalgebra](Stable.lean#L15) of $\mathfrak g$ is a $K$-invariant
Lie subalgebra containing $\iota(\operatorname{Lie}K)$.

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

## Induction from a stable subalgebra

**Proposition.** Let $\mathfrak h\subseteq\mathfrak g$ be stable.
For $Z$ a module for $(\mathfrak h,K)$, the functor
$$
I(Z)=U(\mathfrak g)\otimes_{U(\mathfrak h)}Z
$$
with diagonal $K$-action is left adjoint to restriction.
Both $I$ and restriction are exact, and restriction carries injectives to injectives.

**Proof.** Evaluation at $1\otimes z$ sends a morphism $I(Z)\to X$ to
a morphism $Z\to\operatorname{Res}X$. The inverse sends $f$ to
$u\otimes z\mapsto u f(z)$. Equivariance of $f$ for $\mathfrak h$ makes
this map balanced. Equivariance for $K$ and covariance of the two actions
make it $K$-equivariant. This proves [`inductionAdjunction`](Lie.lean#L205).
The two adjunctions imply [exactness of restriction](Lie.lean#L210).
By the Poincaré–Birkhoff–Witt theorem, $U(\mathfrak g)$ is free as a
right $U(\mathfrak h)$-module. Hence $I$ [preserves monomorphisms](LieExact.lean#L58).
It is right exact by adjunction. For injective $E$ the functor
$\operatorname{Hom}(-,\operatorname{Res}E)$ is therefore exact, by the
same adjunction. This gives [`restriction_preservesInjectives`](LieExact.lean#L105). $\square$

## Restriction of projectives

**Proposition.** Suppose that the coordinate presentation admits the
compact subpair on $\mathfrak k=\iota(\operatorname{Lie}K)$, that complex
points separate regular functions, and that $\mathbb C[K]$ has a normalized
left integral. Then rational coinduction from a stable $\mathfrak h$ is
exact. Restriction from $\mathfrak g$ to $\mathfrak h$ preserves projectives.

**Proof.** Write $C$ for rational coinduction. Let $p:X\to Z$ be an
epimorphism and put $Y=C(Z)$. The counit for induction from $\mathfrak k$,
$$
d:U(\mathfrak g)\otimes_{U(\mathfrak k)}Y\longrightarrow Y,
\qquad u\otimes y\longmapsto uy,
$$
is surjective. By the coinduction adjunction its transpose is an
$(\mathfrak h,K)$-map to $Z$. Compose the transpose with the quotient
map from $U(\mathfrak g)\otimes_{\mathbb C}Y$. The latter tensor product,
with $\mathfrak h$ acting by left multiplication on the first factor,
is free over $U(\mathfrak h)$ by the Poincaré–Birkhoff–Witt theorem.
Consequently the composite lifts through $p$ as an $\mathfrak h$-map.

[Average the lift](../../ClassicalFPP/CompactHomAveraging.lean) over $K$ using the normalized
left integral. For each argument only finite-dimensional compact subspaces
are needed, by rationality of both modules. Covariance and stability of
$\mathfrak h$ preserve $\mathfrak h$-linearity under averaging, and the
original composite is $K$-equivariant. The resulting lift $G$ thus
intertwines both actions. For $A\in\mathfrak k$ differentiation gives
$$
G([A,u]\otimes y+u\otimes Ay)=A\,G(u\otimes y)=G(Au\otimes y).
$$
Hence $G(uA\otimes y)=G(u\otimes Ay)$ and $G$ factors through the
balanced tensor product. Its transpose lifts $d$ through $C(p)$.
Thus $C(p)$ is surjective. As a right adjoint $C$ is already left exact.
The exactness of $C$ implies the projectivity assertion by adjunction.
These are [`lieCoinduction_preservesEpimorphisms`](../../ClassicalFPP/LieRestrictionProjectivity.lean#L169)
and [`restrictLie_preservesProjectiveObjects`](../../ClassicalFPP/LieRestrictionProjectivity.lean#L268). $\square$

## Lean sources

To import the first file, use `import SharedGK.LieInduction.Cofree`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [Cofree](Cofree.lean) | The largest algebraic subrepresentation of functions on words and its evaluation map | [`solutions_hom_ext`](Cofree.lean#L102) |
| [RightAdjoint](RightAdjoint.lean) | Right adjoint to simultaneous restriction | [`restrictionAdjunction`](RightAdjoint.lean#L86) |
| [Stable](Stable.lean) | Lie restriction to a stable subalgebra and rational coinduction | [`coinductionAdjunction`](Stable.lean#L90) |
| [InducedActions](InducedActions.lean) | Covariance and differential compatibility of the induced actions | [`pair_differential`](InducedActions.lean#L95) |
| [Lie](Lie.lean) | Frobenius reciprocity for the enveloping algebra tensor product | [`inductionAdjunction`](Lie.lean#L205) |
| [LieExact](LieExact.lean) | Exactness of Lie induction and preservation of injectives by restriction | [`restriction_preservesInjectives`](LieExact.lean#L105) |
| [GeneratorExtension](GeneratorExtension.lean) | Existence and uniqueness of extension from the inducing vectors | [`existsUnique_on_generators`](GeneratorExtension.lean#L41) |
| [InductionEvaluation](InductionEvaluation.lean) | Evaluation of the balanced tensor product in given coordinates | [`inductionEvaluation_apply`](InductionEvaluation.lean#L57) |
| [InducedComparison](InducedComparison.lean) | Comparison morphism determined by evaluation on generators | [`exists_coinduction_morphism`](InducedComparison.lean#L42) |
| [Intersection](Intersection.lean) | The induction map for an intersection, evaluated on generating vectors | [`intersectionInductionMap_generator`](Intersection.lean#L46) |

## Lemmas and theorems

<details>
<summary>All 28 public lemmas and theorems in this folder</summary>

- **Cofree** — [`solution_mem`](Cofree.lean#L65), [`evaluate_translate`](Cofree.lean#L70), [`shift_coefficients`](Cofree.lean#L82), [`evaluate_extend`](Cofree.lean#L98), [`solutions_hom_ext`](Cofree.lean#L102)
- **RightAdjoint** — [`transpose_evaluate`](RightAdjoint.lean#L62), [`restrictionHom_natural`](RightAdjoint.lean#L75)
- **Stable** — [`restrict_compactAction`](Stable.lean#L79), [`restrict_lieAction`](Stable.lean#L82)
- **InducedActions** — [`inducing_covariance`](InducedActions.lean#L38), [`pair_covariance`](InducedActions.lean#L53), [`pair_differential`](InducedActions.lean#L95)
- **Lie** — [`inclusion`](Lie.lean#L23), [`colinear`](Lie.lean#L25), [`induced_coaction`](Lie.lean#L61), [`pairInduced_hom_ext`](Lie.lean#L156), [`exact_restriction`](Lie.lean#L210)
- **LieExact** — [`induced_eq_id`](LieExact.lean#L23), [`induce_generator`](LieExact.lean#L48), [`induction_preservesMonomorphisms`](LieExact.lean#L58), [`restriction_preservesInjectives`](LieExact.lean#L105)
- **GeneratorExtension** — [`induction_restrict_ext`](GeneratorExtension.lean#L25), [`existsUnique_on_generators`](GeneratorExtension.lean#L41)
- **InductionEvaluation** — [`inductionEvaluation_apply`](InductionEvaluation.lean#L57)
- **InducedComparison** — [`coinduction_ext`](InducedComparison.lean#L29), [`exists_coinduction_morphism`](InducedComparison.lean#L42)
- **Intersection** — [`intersection`](Intersection.lean#L19), [`intersectionInductionMap_generator`](Intersection.lean#L46)

</details>
