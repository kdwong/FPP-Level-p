# Algebraic modules and morphisms

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Let $H$ be a Harish–Chandra pair with complex algebraic group $K$ and complex Lie algebra $\mathfrak g$. The definitions of `HarishChandraPair`, `IsGKModule` and `IsHarishChandraModule` are those of `LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules`. All multiplicities refer to the full group, including its group of components.

Write $H=(\mathfrak g,K)$. We use ABPTV's abelian category `Langlands.HarishChandra.GK H` and its full Serre subcategory `Langlands.HarishChandra.HC H`. An object of the first category consists of a rational $K$-action and a complex Lie algebra action satisfying the adjoint and differential compatibility relations. A morphism is a complex-linear map intertwining both actions. The second category imposes finite generation over $U(\mathfrak g)$ and finiteness of all compact multiplicities. The equivalence `GK.isHC_iff` identifies this condition with `IsHarishChandraModule` for the two actions of the given object. Simplicity and subquotients in the ambient category agree with the corresponding notions for the joint action. Simplicity of an object of the Serre subcategory can be tested in the ambient category.

The equivalence `Langlands.HarishChandra.comoduleEquivalence` identifies rational $K$-representations with comodules over $\mathbb C[K]$. In particular each object $X$ has a unique compact coaction inducing its prescribed $K$-action. A morphism in `GK H` intertwines these coactions. The constructions below take place in the category of joint actions. For a pair in the first universe, the injective presentations allow arbitrary module universes. The projective presentations and the derived induction functors here use modules in the first universe.

**Definition (coordinates of a pair).** Let $A$ be a commutative complex bialgebra with counit $\varepsilon$, and write $\mathfrak k_A$ for the Lie algebra of derivations from $A$ to $\mathbb C$ at $\varepsilon$. Evaluation at the identity identifies the Lie algebra of invariant derivations of $A$ with $\mathfrak k_A$. Under this identification the bracket is the [commutator for convolution](../../ClassicalFPP/RationalLieAction.lean). The data $P$ of [complex coordinates](Coordinates.lean) consist of a Lie homomorphism $\iota:\mathfrak k_A\to\mathfrak g$ and a right $A$-coaction on $\mathfrak g$. A presentation $R$ of $P$ specifies an algebraic Harish–Chandra pair $H=(\mathfrak g,K)$, a bialgebra isomorphism $A\simeq\mathbb C[K]$ and a surjection $\operatorname{Lie}(K)\to\mathfrak k_A$ compatible with differentiation. Under these identifications $\iota$ induces the prescribed embedding of $\operatorname{Lie}(K)$ and the coaction on $\mathfrak g$ induces the adjoint action.

**Lemma (the underlying category).** Fix a presentation $R$ of $P$. The category denoted by `Representations P` is `GK R.pair`. For a right $A$-coaction $c$ on a complex vector space $V$, let $\rho_c$ be its induced $K$-action. Given a Lie algebra action $\sigma$ on $V$, the compatibility and Harish–Chandra conditions in these coordinates are precisely `IsGKModule R.pair` and `IsHarishChandraModule R.pair` applied to $\rho_c$ and $\sigma$, respectively.

**Proof.** The [definitions](Basic.lean) give `Representations P` by abbreviation of `GK R.pair`, and the two predicates by abbreviation of the corresponding predicates on $\rho_c$ and $\sigma$. Given a proof of compatibility, `ofCoefficients` is the object `ofActions` for these actions. The compact coaction of this object equals $c$ by uniqueness of the coefficient map. For an object $Z$ of the Serre subcategory, [`inCoordinates R Z`](../../AlgebraicFPP/HCObject.lean) denotes `Z.obj`, the underlying object of the ambient category. $\square$

**Proposition.** Let $H'=(\mathfrak h,J)$ and let $a:J\to K$ and
$b:\mathfrak h\to\mathfrak g$ be homomorphisms. Suppose that for every
$H$-module the actions obtained by composition with $a$ and $b$ satisfy
the compatibility conditions of $H'$. Then this prescription defines a
functor to $\mathrm{GK}(H')$. In particular, if $a$ is the identity and
$b$ is a Lie automorphism commuting with the $K$-action and fixing
$\iota(\operatorname{Lie}K)$ pointwise, restriction preserves the
Harish–Chandra condition.

**Proof.** Every simultaneous intertwiner is an intertwiner for the two
composite actions. Thus [restriction](Restriction.lean#L17) is the identity
on the underlying linear maps. For the automorphism, covariance follows
from equivariance and the prescribed differential is unchanged. Compact
multiplicities are unchanged as well. The induced map on the enveloping
algebra is an automorphism, so the same finite set of generators suffices
for the twisted action. This proves [`IsHarishChandraModule.comp_lieEquiv`](LiePullback.lean#L92). $\square$

## Lean sources

To import the first file, use `import SharedGK.Modules.Representations`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [Representations](Representations.lean) | Recognition of Harish–Chandra objects and isomorphisms on the two actions | [`isHC_iff`](Representations.lean#L34) |
| [Coordinates](Coordinates.lean) | Compatibility of a Lie action and a rational group action in given coordinates | [`isGKModule_iff`](Coordinates.lean#L107) |
| [Admissibility](Admissibility.lean) | Equivalence of the group and comodule criteria for finite multiplicities | [`multiplicities_iff`](Admissibility.lean#L114) |
| [Basic](Basic.lean) | Harish–Chandra finiteness for a simple module | [`isHC_iff_of_simple`](Basic.lean#L172) |
| [CoactionMaps](CoactionMaps.lean) | Construction of a morphism from its coefficient equations | [`colinear`](CoactionMaps.lean#L39) |
| [GroupCoactions](GroupCoactions.lean) | Naturality of the coaction of an algebraic module | [`coaction_map`](GroupCoactions.lean#L75) |
| [Structure](Structure.lean) | Differentiation of the adjoint action | [`adjoint_differential`](Structure.lean#L54) |
| [Restriction](Restriction.lean) | Simultaneous restriction of the two actions | [`pullback`](Restriction.lean#L17) |
| [Subpairs](Subpairs.lean) | Recognition of a stable subalgebra and the induced pair | [`stable`](Subpairs.lean#L21) |
| [LiePullback](LiePullback.lean) | Preservation of the Harish–Chandra condition by a compatible Lie automorphism | [`IsHarishChandraModule.comp_lieEquiv`](LiePullback.lean#L92) |
| [Extension](Extension.lean) | Extension of the Lie algebra at fixed compact group | [`extendLie`](Extension.lean#L32) |

## Lemmas and theorems

<details>
<summary>All 51 public lemmas and theorems in this folder</summary>

- **Representations** — [`generator_relations`](Representations.lean#L20), [`isGK`](Representations.lean#L29), [`isHC_iff`](Representations.lean#L34), [`group`](Representations.lean#L45), [`lie`](Representations.lean#L49), [`hom_ext`](Representations.lean#L61), [`nonempty_iso_iff`](Representations.lean#L64)
- **Coordinates** — [`point_surjective`](Coordinates.lean#L61), [`separates`](Coordinates.lean#L72), [`action_apply`](Coordinates.lean#L86), [`contraction`](Coordinates.lean#L93), [`isGKModule_iff`](Coordinates.lean#L107)
- **Admissibility** — [`simple_iff_jointlySimple`](Admissibility.lean#L33), [`exists_coaction`](Admissibility.lean#L66), [`colinear_iff`](Admissibility.lean#L84), [`multiplicities_iff`](Admissibility.lean#L114), [`simple_iff`](Admissibility.lean#L144)
- **Basic** — [`compatible_iff`](Basic.lean#L60), [`harishChandra_iff`](Basic.lean#L63), [`Presentation.action_injective`](Basic.lean#L70), [`action_coaction`](Basic.lean#L98), [`compatible`](Basic.lean#L101), [`differential`](Basic.lean#L106), [`covariance`](Basic.lean#L112), [`coaction_ofCoefficients`](Basic.lean#L125), [`coaction_ofCoaction`](Basic.lean#L141), [`isHarishChandra_iff`](Basic.lean#L147), [`admissible`](Basic.lean#L155), [`finite_compactHom`](Basic.lean#L158), [`simple_iff`](Basic.lean#L167), [`isHC_iff_of_simple`](Basic.lean#L172)
- **CoactionMaps** — [`action_eq`](CoactionMaps.lean#L19), [`compatible_of_equations`](CoactionMaps.lean#L24), [`coaction_ofCoaction`](CoactionMaps.lean#L31), [`colinear`](CoactionMaps.lean#L39)
- **GroupCoactions** — [`adjoint_action`](GroupCoactions.lean#L22), [`coaction_action`](GroupCoactions.lean#L59), [`coaction_equations`](GroupCoactions.lean#L63), [`coaction_map`](GroupCoactions.lean#L75)
- **Structure** — [`injective`](Structure.lean#L20), [`adjoint_action`](Structure.lean#L27), [`adjoint_equations`](Structure.lean#L36), [`preservesBracket`](Structure.lean#L42), [`adjoint_differential`](Structure.lean#L54)
- **Subpairs** — [`stable`](Subpairs.lean#L21), [`restricted_adjoint`](Subpairs.lean#L48)
- **LiePullback** — [`isFinitelyGeneratedLieAction_comp_split`](LiePullback.lean#L22), [`isFinitelyGeneratedLieAction_comp_lieEquiv`](LiePullback.lean#L60), [`IsGKModule.comp_lieHom`](LiePullback.lean#L78), [`IsHarishChandraModule.comp_lieEquiv`](LiePullback.lean#L92)
- **Extension** — [`conjugation`](Extension.lean#L21)

</details>
