# An unchanged compact group and the full parabolic

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

**Proposition.** Suppose the homomorphism of compact groups is the identity.
For every $n>0$, $L_n\Pi$ and $R^n\Gamma$ vanish. Consequently, for any of the
[admissible choices of projections](../Normalization/) both normalized inductions
vanish in positive degrees. For the full parabolic, with both projections
equal to the identity of $\mathfrak g$, both degree-zero inductions are
naturally isomorphic to the identity.

**Proof.** Let $H=(\mathfrak g,K)$ and let both compact groups be $K$.

For the Bernstein functor let $\mathcal H$ be the Hecke algebra of the pair. The map $\mathcal H\otimes_{\mathcal H} V\to V$ given by $a\otimes v\mapsto av$ is surjective because every vector has a local identity. If $\sum_i a_i v_i=0$, choose a local identity $e$ on the corresponding tensor. The balancing relation gives
```math
\sum_i a_i\otimes v_i=\sum_i ea_i\otimes v_i=e\otimes\sum_i a_i v_i=0.
```
Evaluation thus gives a natural isomorphism.
This is [`regularBernsteinIso`](../CompactFunctors/RegularBernstein.lean#L122). Ordinary restriction is
the identity up to natural isomorphism, hence so is its right adjoint by
[`ordinaryZuckermanIso`](FixedCompactGroup.lean#L41). Both functors are exact.
The positive-degree assertion follows by applying them to projective
and injective resolutions, respectively. For the full parabolic the
determinant of the zero radical is trivial. Restriction to the full Lie
subalgebra is an equivalence. Its adjoints cancel it by the corresponding
unit and counit isomorphisms. In degree zero this proves
[`leftInductionIso`](FullLeft.lean#L36) and [`inductionIso`](FullParabolic.lean#L105). $\square$

**Corollary (the full parabolic).** Let $H$ be any algebraic Harish–Chandra pair as above and let $F$ be either normalized induction functor in degree zero for the full parabolic. There is a natural isomorphism $e:F\to\mathrm{Id}$ such that for every object $Y$ and every compact type $\tau$, the map $e_Y$ identifies $F(Y)[\tau]$ with $Y[\tau]$. Here $Y[\tau]$ denotes the sum of the images of all compact intertwiners from $\tau$ to $Y$. For every sesquilinear form $h$ on $Y$ the positive and negative indices of $e_Y^*h$ on $F(Y)[\tau]$ equal those of $h$ on $Y[\tau]$.

**Proof.** Take the natural isomorphisms constructed above. Composition with $e_Y$ and its inverse gives inverse bijections of the spaces of intertwiners. Taking sums of their images proves the first assertion. The restrictions of $e_Y$ and its inverse then identify the definite subspaces for each sign, preserving their dimensions. This proves the second assertion. $\square$

The isotypic assertion is [`theorem23_identity`](FullSignatures.lean#L32). On the
space of copies of a compact type, pullback of a multiplicity form along
the induced isomorphism of intertwiner spaces preserves its factorization
and both indices by [`compactCopiesIso_inertia`](../MultiplicitySpaces/MultiplicitySpaces.lean#L108). This gives
[`theorem23_identity_multiplicities`](../MultiplicitySpaces/MultiplicitySpaces.lean#L161) for every such factor.

## Lean sources

To import the first file, use `import SharedGK.FullParabolic.FullParabolic`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [FullParabolic](FullParabolic.lean) | The zero radical, trivial determinant and degree-zero right functor | [`inductionIso`](FullParabolic.lean#L105) |
| [FixedCompactGroup](FixedCompactGroup.lean) | Positive-degree vanishing on both sides when the compact map is the identity | [`rightInduction_succ`](FixedCompactGroup.lean#L59) |
| [FullLeft](FullLeft.lean) | The degree-zero left functor for the full parabolic | [`leftInductionIso`](FullLeft.lean#L36) |
| [FullSignatures](FullSignatures.lean) | Preservation of isotypic spaces and both indices of the form | [`theorem23_identity`](FullSignatures.lean#L32) |

## Lemmas and theorems

<details>
<summary>All 14 public lemmas and theorems in this folder</summary>

- **FullParabolic** — [`fullStable`](FullParabolic.lean#L24), [`zeroRadical`](FullParabolic.lean#L42), [`determinant_eq_one`](FullParabolic.lean#L47), [`full`](FullParabolic.lean#L84), [`faithful`](FullParabolic.lean#L92)
- **FixedCompactGroup** — [`rightDerived_isZero`](FixedCompactGroup.lean#L16), [`leftDerived_isZero`](FixedCompactGroup.lean#L24), [`rightZuckerman_succ`](FixedCompactGroup.lean#L45), [`leftBernstein_succ`](FixedCompactGroup.lean#L50), [`rightInduction_succ`](FixedCompactGroup.lean#L59), [`leftInduction_succ`](FixedCompactGroup.lean#L63)
- **FullLeft** — [`opposed`](FullLeft.lean#L17)
- **FullSignatures** — [`ABPTV.fullLayer_of_iso`](FullSignatures.lean#L26), [`theorem23_identity`](FullSignatures.lean#L32)

</details>
