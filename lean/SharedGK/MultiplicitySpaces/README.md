# Forms on compact multiplicity spaces

[Results and proofs](../../CohomologicalInduction.md#results-and-proofs) · [All subjects](../README.md) · [Catalogue](../../CohomologicalInduction/README.md)

Let $X$ be a Harish–Chandra module for $(\mathfrak g,K)$,
let $V$ be a simple finite-dimensional rational $K$-module and
let $M_X(V)=\operatorname{Hom}_K(V,X)$. For $I\subseteq X$ a linear subspace set
$$
M_I(V)=\{f\in M_X(V):f(V)\subseteq I\}.
$$
This definition uses the given inclusion $I\subseteq X$. The
[identification with comodule intertwiners](MultiplicitySpaces.lean#L51)
preserves evaluation. For the positive and negative indices of a form we use
the [inertia convention](../HermitianForms/).

## The form on the space of copies

**Proposition.** Let $\gamma$ be the given conjugation of the compact
algebraic group, and suppose that its complex points separate regular
functions. Let $a$ be a positive definite invariant
Hermitian form on $V$ and $h$ a nondegenerate invariant Hermitian form
on $X$. Invariance of a form $d$ means
$d(\gamma(k)v,kw)=d(v,w)$ for every $k\in K$ and all $v,w$ in its domain.
Then there is a nondegenerate Hermitian form
$m$ on $M_X(V)$ such that
$$
h(fv,gw)=m(f,g)a(v,w).
$$
Replacing the positive reference form changes $m$ by a positive scalar.
If $\operatorname{in}(m;M_X(V))=(p,q)$, then
$$
p+q=\dim M_X(V),\qquad
\operatorname{in}(h;X[V])=(\dim V)(p,q),
$$
where $X[V]$ is the sum of the images of all intertwiners from $V$.

**Proof.** Define $f^*:X\to V$ by $a(v,f^*x)=h(fv,x)$. Invariance
gives $a(\gamma(k)v,f^*(kx))=h(fv,x)=a(\gamma(k)v,k f^*x)$.
Nondegeneracy of $a$ implies that $f^*g$ commutes with $K$. By Schur’s lemma it is
scalar, so the [multiplicity form](HomMultiplicity.lean#L31) is
$m(f,g)=(\dim V)^{-1}\operatorname{tr}(f^*g)$. Interchanging the two
arguments shows that $m$ is Hermitian. A vector in its radical represents
a copy orthogonal to every copy of $V$. Invariance and complete reducibility
make this copy orthogonal to the other isotypic components as well.
Nondegeneracy of $h$ therefore gives
[nondegeneracy of $m$](MultiplicityNondegenerate.lean#L23).

Evaluation at any fixed $0\neq v\in V$ gives
$m'(f,g)=a(v,v)m(f,g)/a'(v,v)$. Hence the two factors have the
[same inertia on every subspace](MultiplicityNormalization.lean#L44).
The [dimension formula](MultiplicityDimension.lean#L24) follows
by diagonalizing $m$. Tensoring a definite subspace with an orthonormal basis
of $V$ gives $\dim V$ mutually orthogonal copies of it in $X[V]$.
These dimensions give lower bounds for both indices. Their sum is
$\dim V\dim M_X(V)$, which bounds $\dim X[V]$ from above by evaluation.
Both inequalities are equalities. This proves
[`IsMultiplicityForm.isotypic_inertia`](MultiplicityIsotypic.lean#L51). $\square$

## Comparison of the two signs

**Lemma.** Let $U$ and $V$ be the nonzero compact types in the Levi and
ambient modules $Z$ and $X$, with positive reference forms $a_U,a_V$.
Let $b_U,h_V$ be multiplicity forms for $b,h$ on those modules.
Suppose that there are a linear injection $i:U\to V$, a linear map
$j:M_Z(U)\to M_I(V)$ and $c>0$ such that
$$
h((jf)(iu),(jg)(iw))=c\,b(fu,gw)
$$
for all $u,w\in U$ and $f,g\in M_Z(U)$. Then
$$
\operatorname{in}(b_U;M_Z(U))
 \leq\operatorname{in}(h_V;M_I(V))
 \leq\operatorname{in}(h_V;M_X(V)).
$$

**Proof.** Fix $u=w\ne0$. The equality gives
$h_V(jf,jg)=c\,a_U(u,u)b_U(f,g)/a_V(iu,iu)$.
The factor is strictly positive. Thus $j$ is injective on every definite
subspace of either sign. The second inequality follows by inclusion.
This is [`MultiplicityTransfer.indices`](MultiplicitySignatures.lean#L151). $\square$

For the comparison of [Theorem 2.3](../../AlgebraicFPP.lean#L198),
one first chooses a single invariant form $b$ on $Z$. For each matched
pair of types the proof then supplies the three data $i,j,c$ above.
The [proof of equation (1)](../../CohomologicalInduction/Proofs.md)
records the construction in the selected subquotient.

## Lean sources

To import the first file, use `import SharedGK.MultiplicitySpaces.MultiplicitySignatures`.

| File | Mathematical content | Principal declaration |
| --- | --- | --- |
| [MultiplicitySignatures](MultiplicitySignatures.lean) | Comparison of both indices by transfer of the evaluation pairing | [`MultiplicityTransfer.indices`](MultiplicitySignatures.lean#L151) |
| [HomMultiplicity](HomMultiplicity.lean) | Existence of the Hermitian factor on the intertwiner space | [`exists_multiplicityForm`](HomMultiplicity.lean#L31) |
| [MultiplicityLifts](MultiplicityLifts.lean) | Lifting compact intertwiners and transporting the factorization | [`multiplicityTransfer_of_lift`](MultiplicityLifts.lean#L21) |
| [MultiplicityNormalization](MultiplicityNormalization.lean) | Positive proportionality of multiplicity forms | [`IsMultiplicityForm.exists_pos_smul`](MultiplicityNormalization.lean#L21) |
| [MultiplicityNondegenerate](MultiplicityNondegenerate.lean) | Nondegeneracy of the multiplicity form | [`IsMultiplicityForm.nondegenerate_of_compact`](MultiplicityNondegenerate.lean#L23) |
| [MultiplicityDimension](MultiplicityDimension.lean) | The two indices sum to the dimension of the compact intertwiner space | [`compact_signature_dimension`](MultiplicityDimension.lean#L24) |
| [MultiplicityVectors](MultiplicityVectors.lean) | Negative vectors obtained from negative multiplicities in the selected image | [`IsMultiplicityForm.negative_in_layer`](MultiplicityVectors.lean#L47) |
| [MultiplicityBound](MultiplicityBound.lean) | A bound for definite subspaces in the isotypic component | [`IsMultiplicityForm.mul_definiteIndex_le`](MultiplicityBound.lean#L60) |
| [MultiplicityIsotypic](MultiplicityIsotypic.lean) | The dimension factor relating the two signatures | [`IsMultiplicityForm.isotypic_inertia`](MultiplicityIsotypic.lean#L51) |
| [MultiplicitySpaces](MultiplicitySpaces.lean) | Transport of multiplicity forms and both indices for the full parabolic | [`theorem23_identity_multiplicities`](MultiplicitySpaces.lean#L161) |
| [LeftMultiplicitySignatures](LeftMultiplicitySignatures.lean) | Both inequalities for the selected constituent of left induction | [`selectedLeftWithMultiplicities`](LeftMultiplicitySignatures.lean#L156) |

## Lemmas and theorems

<details>
<summary>All 34 public lemmas and theorems in this folder</summary>

- **MultiplicitySignatures** — [`MultiplicityTransfer.smul`](MultiplicitySignatures.lean#L58), [`MultiplicityTransfer.exists_form`](MultiplicitySignatures.lean#L66), [`IsMultiplicityForm.smul`](MultiplicitySignatures.lean#L79), [`IsMultiplicityForm.isSymm`](MultiplicitySignatures.lean#L87), [`IsMultiplicityForm.reindex`](MultiplicitySignatures.lean#L103), [`MultiplicityTransfer.reindex`](MultiplicitySignatures.lean#L113), [`MultiplicityTransfer.indices`](MultiplicitySignatures.lean#L151)
- **HomMultiplicity** — [`exists_multiplicityForm`](HomMultiplicity.lean#L31)
- **MultiplicityLifts** — [`multiplicityTransfer_of_lift`](MultiplicityLifts.lean#L21), [`simultaneous_twist_evaluation`](MultiplicityLifts.lean#L42), [`multiplicityForm_of_transport`](MultiplicityLifts.lean#L64)
- **MultiplicityNormalization** — [`IsMultiplicityForm.exists_pos_smul`](MultiplicityNormalization.lean#L21), [`IsMultiplicityForm.inertia_eq`](MultiplicityNormalization.lean#L44), [`invariant_reference_of_nonzero`](MultiplicityNormalization.lean#L54)
- **MultiplicityNondegenerate** — [`IsMultiplicityForm.nondegenerate_of_compact`](MultiplicityNondegenerate.lean#L23)
- **MultiplicityDimension** — [`compact_signature_dimension`](MultiplicityDimension.lean#L24)
- **MultiplicityVectors** — [`IsMultiplicityForm.exists_signed_vector`](MultiplicityVectors.lean#L22), [`IsMultiplicityForm.negative_in_layer`](MultiplicityVectors.lean#L47), [`IsMultiplicityForm.negative_in_isotypic`](MultiplicityVectors.lean#L54)
- **MultiplicityBound** — [`orthonormal_basis_of_positive_reference`](MultiplicityBound.lean#L45), [`IsMultiplicityForm.mul_definiteIndex_le`](MultiplicityBound.lean#L60)
- **MultiplicityIsotypic** — [`definiteIndex_pos_iff`](MultiplicityIsotypic.lean#L18), [`IsMultiplicityForm.isotypic_inertia`](MultiplicityIsotypic.lean#L51), [`IsMultiplicityForm.negative_in_isotypic_iff`](MultiplicityIsotypic.lean#L73)
- **MultiplicitySpaces** — [`MultiplicityTransfer.inequalities`](MultiplicitySpaces.lean#L33), [`exists_copy_equiv`](MultiplicitySpaces.lean#L51), [`finite_compact_copies`](MultiplicitySpaces.lean#L67), [`compactCopiesIso_inertia`](MultiplicitySpaces.lean#L108), [`fullMultiplicityLayer_of_iso`](MultiplicitySpaces.lean#L148), [`theorem23_identity_multiplicities`](MultiplicitySpaces.lean#L161)
- **LeftMultiplicitySignatures** — [`inequalities_of_rational_pairing`](LeftMultiplicitySignatures.lean#L52), [`multiplicities_of_datum`](LeftMultiplicitySignatures.lean#L79), [`unique_of_left_correspondence`](LeftMultiplicitySignatures.lean#L123), [`selectedLeftWithMultiplicities`](LeftMultiplicitySignatures.lean#L156)

</details>
