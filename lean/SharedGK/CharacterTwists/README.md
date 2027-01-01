# Character twists and determinant characters

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

**Definition.** A [character of a pair](CharacterData.lean#L29)
$H=(\mathfrak g,K)$ consists of an algebraic character $\chi$ of $K$
and a $K$-invariant Lie homomorphism $\eta:\mathfrak g\to\mathbb C$
whose restriction to the embedded compact Lie algebra is $d\chi$.
The twist $T_\chi$ replaces the actions $(\pi,\sigma)$ by
```math
k\longmapsto\chi(k)\pi(k),\qquad
X\longmapsto\sigma(X)+\eta(X)\,\mathrm{id}.
```

**Proposition.** The twist is an exact equivalence with inverse given by
$(\chi^{-1},-\eta)$. Let $r:J\to K$ be a
[compatible change of compact group](../CompactFunctors/) with fixed Lie algebra.
Write $\Gamma$ for the right adjoint of restriction. If the two characters
satisfy $\psi=\chi\circ r$ and have equal Lie differentials on the whole
Lie algebra, then for each $n\geq 0$ there is a natural isomorphism
```math
T_\chi R^n\Gamma \simeq R^n\Gamma\, T_\psi .
```

**Proof.** Invariance of $\eta$ and the differential condition give the
[two compatibility identities](TwistEquations.lean#L83).
The inverse twist cancels the two scalar factors on the group and the two
scalar terms on the Lie algebra. The identity on the underlying spaces gives
the unit and counit of [`twistEquivalence`](DirectTwist.lean#L40).
The compatibility of characters gives [`restrictionTwistIso`](DirectTwist.lean#L61)
by the identity on vectors. Taking right adjoints in the corresponding
formula for the inverse characters gives [`zuckermanTwistIso`](DirectTwist.lean#L98).
An equivalence carries injectives to injectives. Applying the isomorphism
to an injective resolution and taking cohomology proves
[`rightZuckermanTwistIso`](DirectTwist.lean#L106). $\square$

## Lean sources

To import the first file, use `import SharedGK.CharacterTwists.CharacterData`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [CharacterData](CharacterData.lean) | Group characters and their compatible differentials | [`PairCharacter`](CharacterData.lean#L29) |
| [InverseCharacter](InverseCharacter.lean) | The differential of the inverse character | [`inversePairCharacter_differential`](InverseCharacter.lean#L51) |
| [Characters](Characters.lean) | Inverse twists and identity maps on spaces of intertwiners | [`untwistEquivalence`](Characters.lean#L216) |
| [CharacterRestriction](CharacterRestriction.lean) | Restriction of compatible character twists | [`pairCharacterTwist_restriction_iff`](CharacterRestriction.lean#L91) |
| [CharacterAdjunction](CharacterAdjunction.lean) | Twisting injectives, coinduced modules and Zuckerman modules | [`pairCharacterTwist_coinduced`](CharacterAdjunction.lean#L37) |
| [TwistEquations](TwistEquations.lean) | Covariance and differential identities for a twist | [`twist_equations`](TwistEquations.lean#L83) |
| [Twist](Twist.lean) | The two actions of the twisted module | [`twisted_lieAction`](Twist.lean#L33) |
| [DirectTwist](DirectTwist.lean) | Natural commutation of compatible twists with the derived Zuckerman functors | [`rightZuckermanTwistIso`](DirectTwist.lean#L106) |
| [DerivedTwist](DerivedTwist.lean) | The derived commutation isomorphism in given coordinates | [`zuckermanDerivedCharacterTwistIso`](DerivedTwist.lean#L86) |
| [DeterminantData](DeterminantData.lean) | Determinant coefficient and its character | [`determinantCharacter`](DeterminantData.lean#L57) |
| [Determinant](Determinant.lean) | The trace formula for the differential of the determinant | [`pairDeterminantCharacter_one_apply`](Determinant.lean#L32) |

## Lemmas and theorems

<details>
<summary>All 27 public lemmas and theorems in this folder</summary>

- **CharacterData** — [`tangentFunctional_groupLike_pow`](CharacterData.lean#L37)
- **InverseCharacter** — [`inversePairCharacter_differential`](InverseCharacter.lean#L51)
- **Characters** — [`characterTwist_colinear_iff`](Characters.lean#L49), [`pairCharacterTwist_coaction`](Characters.lean#L85), [`pairCharacterTwist_coact`](Characters.lean#L90), [`pairCharacterTwist_action`](Characters.lean#L97), [`pairCharacterTwist_intertwines_iff`](Characters.lean#L104), [`pairCharacterTwist_atPoint`](Characters.lean#L133), [`pairCharacterTwist_cancel_intertwines`](Characters.lean#L177), [`pairCharacterTwist_inverse_intertwines`](Characters.lean#L202), [`pairCharacterTwist_reverse_inverse_intertwines`](Characters.lean#L209)
- **CharacterRestriction** — [`pairCharactersCompatible_inverse`](CharacterRestriction.lean#L26), [`pairCharacterTwist_restriction_iff`](CharacterRestriction.lean#L91), [`pairRestriction_comp_source`](CharacterRestriction.lean#L124), [`pairRestriction_comp_target`](CharacterRestriction.lean#L136), [`pairCharacterTwist_move_right_restriction`](CharacterRestriction.lean#L149)
- **CharacterAdjunction** — [`pairCharacterTwist_move_right`](CharacterAdjunction.lean#L17), [`pairCharacterTwist_injective`](CharacterAdjunction.lean#L26), [`pairCharacterTwist_coinduced`](CharacterAdjunction.lean#L37), [`pairCharacterTwist_zuckerman`](CharacterAdjunction.lean#L53)
- **TwistEquations** — [`twist_equations`](TwistEquations.lean#L83)
- **Twist** — [`twisted_lieAction`](Twist.lean#L33), [`twisted_compactAction`](Twist.lean#L38)
- **DeterminantData** — [`determinantCharacter_one_apply`](DeterminantData.lean#L81), [`determinantCharacter_one_value`](DeterminantData.lean#L86)
- **Determinant** — [`pairDeterminantCharacter_one_apply`](Determinant.lean#L32), [`pairDeterminantCharacter_one_value`](Determinant.lean#L37)

</details>
