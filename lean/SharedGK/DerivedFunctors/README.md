# Derived induction and change of compact group

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Use the [normalized inflations](../Normalization/) of the Levi coefficient
$Z^\#$, and the [compact functors](../CompactFunctors/) $\Pi$ and $\Gamma$
for the change $r:J\to K$. In degree $n$ one applies $L_n\Pi$ to
ordinary induction from $\overline{\mathfrak q}$ and $R^n\Gamma$ to
rational coinduction from $\mathfrak q$. See the
[definitions of $\mathcal L_{\mathfrak q,n}$ and $\mathcal R^n_{\mathfrak q}$](../../CohomologicalInduction.md#definitions).

## Restriction and compact change

**Proposition.** Suppose $\mathfrak h\subseteq\mathfrak g$ is stable
for both pairs. For $G=K,J$ let $U_G$ be restriction from $\mathfrak g$
to $\mathfrak h$ at fixed group $G$. Write $\Gamma_{\mathfrak a}$ for
the Zuckerman functor for $r$ with Lie algebra $\mathfrak a$.
Then for $n\geq 0$ there is a natural isomorphism
$$
 U_K R^n\Gamma_{\mathfrak g}\simeq R^n\Gamma_{\mathfrak h}\,U_J .
$$

**Proof.** The enveloping tensor product defining Lie induction has
the same generators and relations before and after restriction of the
compact action. The identity on the generating vectors gives
[`changeInduction`](CompactBaseChange.lean#L66). The isomorphism of the two
right adjoints gives [`changeZuckerman`](CompactBaseChange.lean#L74) and
[identifies their counits](CompactBaseCounit.lean#L34).
By [exactness of Lie induction and restriction](../LieInduction/),
$U_J$ carries injectives to injectives and $U_K$ commutes with cohomology.
Apply the ordinary isomorphism to an injective resolution. This proves
[`changeRightZuckerman`](CompactBaseChange.lean#L80). $\square$

## Compact multiplicities

**Proposition.** For a compatible compact change with the point-separation
and linear reductivity hypotheses of
[the finite-multiplicity theorem](../../ClassicalFPP/DerivedZuckermanFiniteMultiplicity.lean#L98),
if $V$ has finite $J$-multiplicities, then $R^n\Gamma(V)$ has finite
$K$-multiplicities for every $n\geq 0$.

**Proof.** Restrict to the image of the compact Lie algebra
$\mathfrak k=\operatorname{Lie}(K)$ by the preceding proposition. For a
finite-dimensional compact type $T$, the relative cochain complex for
$\mathfrak k$ and $\mathfrak j=\operatorname{Lie}(J)$ has terms given by
$J$-intertwiners from $\bigwedge^i(\mathfrak k/\mathfrak j)\otimes T$
to $V$. These are finite dimensional by
[`finite_hom_finite_source`](../Subquotients/FiniteSources.lean#L106). The cohomology in degree $n$
computes the desired space. $\square$

**Proposition.** In the [proper parabolic setting](../ParabolicPairs/), put
$I(Z)=U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})} Z^\#$
and $D(Z)=\operatorname{Coind}^{\mathfrak g}_{\mathfrak q}(Z^\#)_{\mathrm{rat}}$.
Restrict both to $(\mathfrak k,J)$. For every finite-dimensional $K$-type $T$,
the following isomorphisms hold, with $T^\vee$ the finite-dimensional dual
restricted to $J$.
$$
\begin{aligned}
\operatorname{Hom}_K(T,\mathcal L_{\mathfrak q,n}Z)
 &\simeq H_n(\mathfrak k,J; I(Z)\otimes T^\vee),\\
\operatorname{Hom}_K(T,\mathcal R^n_{\mathfrak q}Z)
 &\simeq H^n(\mathfrak k,J; D(Z)\otimes T^\vee).
\end{aligned}
$$
Here relative chains use $J$-coinvariants and relative cochains use
$J$-invariants, with exterior powers of $\mathfrak k/\mathfrak j$.

**Proof.** On the left, restrict the derived Bernstein functor to
$\mathfrak k$, then apply the compact
[relative homology comparison](../../ClassicalFPP/LeftCohomologicalRelativeMultiplicity.lean#L50)
to a projective resolution of the restricted inducing coefficient.
On the right, use the preceding restriction isomorphism and the
[relative cohomology comparison](../../ClassicalFPP/RightCohomologicalRelativeMultiplicity.lean#L79)
for an injective resolution of the restricted coinducing coefficient. $\square$

## Vanishing above the middle degree

**Corollary.** Set $S=\dim(\mathfrak u\cap\mathfrak k)$.
For arbitrary $Z$ the left functor vanishes for $n>S$ and the right
functor for $n>2S$. With the compatible real structure and admissible $Z$,
the right functor also vanishes for $n>S$.

**Proof.** The dimension of $\mathfrak k/\mathfrak j$ is $2S$, which gives
the [cohomological bound](../../ClassicalFPP/RightCohomologicalVanishing.lean#L101).
On the left the normalized opposite coefficient tensored with $T^\vee$ has
the [freeness property](../../ClassicalFPP/OppositeInducedCompactTensor.lean#L123)
of the [relative homology vanishing theorem](../../ClassicalFPP/CompactRelativeFreeHomology.lean#L56).
Thus every compact Hom space is zero for $n>S$. Every nonzero rational module
contains a nonzero finite-dimensional compact submodule, proving
[`leftCohomologicalInduction_isZero_above_degree`](../../ClassicalFPP/LeftCohomologicalVanishing.lean#L35).
Apply [Hermitian duality](../HermitianForms/) to the restricted dual of $Z$.
Finite multiplicities give the
[bidual isomorphism](../../ClassicalFPP/RightCohomologicalVanishing.lean#L33).
The preceding left vanishing now gives the
[sharper right vanishing](../../ClassicalFPP/RightCohomologicalVanishing.lean#L175). $\square$

## Lean sources

To import the first file, use `import SharedGK.DerivedFunctors.RightDerived`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [RightDerived](RightDerived.lean) | Right derived induction from a stable projection | [`rightCohomologicalInduction`](RightDerived.lean#L23) |
| [Derived](Derived.lean) | Left derived induction for opposed projections | [`leftCohomologicalInduction`](Derived.lean#L24) |
| [CompactBaseChange](CompactBaseChange.lean) | Change of compact group and restriction to a common stable Lie subalgebra | [`changeRightZuckerman`](CompactBaseChange.lean#L80) |
| [CompactBaseCounit](CompactBaseCounit.lean) | Preservation of evaluation under the comparison of right adjoints | [`changeZuckerman_counit`](CompactBaseCounit.lean#L34) |
| [DerivedCoefficient](DerivedCoefficient.lean) | Change of coefficient presentation in each degree | [`coefficientRightZuckerman`](DerivedCoefficient.lean#L22) |
| [DerivedSquare](DerivedSquare.lean) | Commutation of the derived comparison square | [`projectionIso_square`](DerivedSquare.lean#L36) |
| [AdjunctionCounit](AdjunctionCounit.lean) | Transformation of counits under an isomorphism of left adjoints | [`rightComparison_counit`](AdjunctionCounit.lean#L14) |

## Lemmas and theorems

<details>
<summary>All 4 public lemmas and theorems in this folder</summary>

- **CompactBaseChange** — [`extendGenerators_linear`](CompactBaseChange.lean#L44)
- **CompactBaseCounit** — [`changeZuckerman_counit`](CompactBaseCounit.lean#L34)
- **DerivedSquare** — [`projectionIso_square`](DerivedSquare.lean#L36)
- **AdjunctionCounit** — [`rightComparison_counit`](AdjunctionCounit.lean#L14)

</details>
