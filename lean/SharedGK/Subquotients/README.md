# Admissibility, compact multiplicities and subquotients

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

**Definition.** A rational $K$-module $X$ is *admissible* if
$\operatorname{Hom}_K(T,X)$ is finite dimensional for each irreducible
finite-dimensional rational $K$-module $T$. A subquotient of an object $Y$
of $\mathrm{GK}(H)$ is an object $X$ for which there are a monomorphism
$i:N\hookrightarrow Y$ and an epimorphism $p:N\twoheadrightarrow X$.
The [categorical criterion](SubquotientCriterion.lean#L27) is equivalent to
the existence of such maps on the underlying spaces intertwining both actions.

**Lemma.** If $X$ is admissible, then $\operatorname{Hom}_K(T,X)$ is
finite dimensional for every finite-dimensional rational $T$.

**Proof.** Induct on $\dim T$. The zero and simple cases follow from the
definition. For a nonzero proper submodule $T'$ use left exactness in the
first variable to obtain
$$
0\longrightarrow \operatorname{Hom}_K(T/T',X)
 \longrightarrow \operatorname{Hom}_K(T,X)
 \longrightarrow \operatorname{Hom}_K(T',X).
$$
Both outside spaces are finite dimensional by induction. This argument
also proves [`finite_hom_finite_source`](FiniteSources.lean#L106) for comodules over
a commutative complex bialgebra. $\square$

**Proposition.** Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair.
If $Y$ is admissible, every subquotient $X$ of $Y$ is admissible.
If $X$ is simple, then $X$ is a Harish–Chandra module.

**Proof.** For any finite-dimensional rational $T$, postcomposition with $i$
embeds $\operatorname{Hom}_K(T,N)$ in $\operatorname{Hom}_K(T,Y)$.
By linear reductivity, postcomposition with $p$ is
[surjective](Multiplicities.lean#L147) onto $\operatorname{Hom}_K(T,X)$.
This proves admissibility. If $X$ is simple, a nonzero vector belongs to a
finite-dimensional $K$-stable space $W$. By covariance, $U(\mathfrak g)W$
is $K$-stable. Simplicity implies $U(\mathfrak g)W=X$. Apply
[`harishChandra_of_simple_subquotient`](Subquotients.lean#L44). $\square$

## Lean sources

To import the first file, use `import SharedGK.Subquotients.FiniteSources`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [FiniteSources](FiniteSources.lean) | Finiteness of the intertwiner space for every finite-dimensional source | [`finite_hom_finite_source`](FiniteSources.lean#L106) |
| [Multiplicities](Multiplicities.lean) | Lifting of compact intertwiners across a surjection | [`postcompose_surjective`](Multiplicities.lean#L147) |
| [Subobjects](Subobjects.lean) | Subquotients represented by a monomorphism and an epimorphism | [`IsSubquotient`](Subobjects.lean#L15) |
| [Subquotients](Subquotients.lean) | Admissibility of subquotients and the Harish–Chandra condition for simple ones | [`harishChandra_of_simple_subquotient`](Subquotients.lean#L44) |
| [SubquotientCriterion](SubquotientCriterion.lean) | Equivalence of categorical and joint-action subquotients | [`isSubquotient_iff`](SubquotientCriterion.lean#L27) |
| [JointIsomorphism](JointIsomorphism.lean) | Invariance of the subquotient condition under isomorphisms | [`jointSubquotient_iff_of_iso`](JointIsomorphism.lean#L27) |
| [Constituents](Constituents.lean) | Simplicity, occurrence and subquotients of joint representations | [`joint_subquotient_iff`](Constituents.lean#L53) |
| [JointIsotypic](JointIsotypic.lean) | Equality of the isotypic subspaces and the occurrence criteria | [`occurs_on_hc`](JointIsotypic.lean#L88) |

## Lemmas and theorems

<details>
<summary>All 26 public lemmas and theorems in this folder</summary>

- **FiniteSources** — [`finite_hom_of_sub_and_quotient`](FiniteSources.lean#L26), [`finite_hom_simple`](FiniteSources.lean#L70), [`finite_hom_finite_source`](FiniteSources.lean#L106)
- **Multiplicities** — [`evaluation_tmul`](Multiplicities.lean#L25), [`range_evaluation`](Multiplicities.lean#L30), [`factorsThroughKernel_iff`](Multiplicities.lean#L50), [`kernel_postcomp_injective`](Multiplicities.lean#L65), [`postcomp_surjective_of_section`](Multiplicities.lean#L73), [`postcomp_surjective_of_finite_splittings`](Multiplicities.lean#L84), [`postcompose_injective`](Multiplicities.lean#L142), [`postcompose_surjective`](Multiplicities.lean#L147)
- **Subquotients** — [`admissible_of_subquotient`](Subquotients.lean#L24), [`harishChandra_of_simple_subquotient`](Subquotients.lean#L44)
- **SubquotientCriterion** — [`mono_of_injective`](SubquotientCriterion.lean#L17), [`epi_of_surjective`](SubquotientCriterion.lean#L20), [`isSubquotient_iff`](SubquotientCriterion.lean#L27), [`GK.simple_iff`](SubquotientCriterion.lean#L41), [`HC.simple_iff`](SubquotientCriterion.lean#L95)
- **JointIsomorphism** — [`jointSubquotient_iff_of_iso`](JointIsomorphism.lean#L27)
- **Constituents** — [`joint_subquotient_iff`](Constituents.lean#L53)
- **JointIsotypic** — [`action_eq_points`](JointIsotypic.lean#L22), [`isotypic_eq`](JointIsotypic.lean#L29), [`LeviCompactType.joint_isotypic`](JointIsotypic.lean#L55), [`occurs_iff_containsType`](JointIsotypic.lean#L61), [`CompactType.joint_isotypic`](JointIsotypic.lean#L83), [`occurs_on_hc`](JointIsotypic.lean#L88)

</details>
