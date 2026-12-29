# The bottom-layer signature inequalities

[Directory of results and proofs](../CohomologicalInduction.md#results-and-proofs) · [Proofs by subject](../SharedGK/README.md) · [Statement of Theorem 2.3](../verification/README.md)

We prove the two inequalities in [equation (1), p. 4](../../paper/FPP_Classical.pdf#page=4).
The proofs of the general results on cohomological induction are in the
[subject folders](../SharedGK/README.md). We use the following results.

| Result | Proof |
| --- | --- |
| Normalization and comparison on the generating vectors | [Ordinary induction and coinduction](../SharedGK/Normalization/) |
| Restriction to the compact Lie algebra and compatibility of the two comparisons | [Change of group](../SharedGK/DerivedFunctors/), [middle degree](../SharedGK/Comparison/), [Hermitian duality](../SharedGK/HermitianForms/) |
| Existence and uniqueness of the inducing object and selected constituent | [The lowest types](../SharedGK/LowestTypes/) |
| Equality of the two images in the selected quotient | [The bottom-layer maps](../SharedGK/BottomLayer/) |
| Existence, normalization and inertia of multiplicity forms | [Spaces of copies](../SharedGK/MultiplicitySpaces/) |

## Notation and statement

Fix the [proper parabolic and Cartan data](../verification/README.md#the-proper-parabolic)
of Theorem 2.3. Write $\mathfrak q=\mathfrak l\ltimes\mathfrak u$,
$J=K\cap L$ and $s=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$.
Let $X$ be the simple ambient Harish–Chandra module and let $\mu$ be
the highest weight of the chosen lowest $K$-type. Assume
$\mathfrak q\supseteq\mathfrak q_{\lambda_a(\mu)}$ with the
[chamber projection and positive systems of the correspondence](../SharedGK/LowestTypes/README.md#the-correspondence).
Let $Z$ be the corresponding simple Levi module and let
$\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)$, where the subtracted weight
is that of $\det(\mathfrak u\cap\mathfrak p)$. Fix the selected realization
$$
\mathcal L_{\mathfrak q,s}(Z)\xleftarrow{\ i\ }N\xrightarrow{\ p\ }X,\qquad
I=p(i^{-1}(\operatorname{im} b_Z)),
$$
where $i$ is injective, $p$ is surjective and $b_Z$ is the
[left bottom-layer map](../SharedGK/BottomLayer/LeftBottomLayer.lean#L85).

For a compact type $V$ write $M_X(V)=\operatorname{Hom}_K(V,X)$ and
$M_I(V)=\{f\in M_X(V): f(V)\subseteq I\}$. For a Levi type $U$ write
$M_Z(U)=\operatorname{Hom}_J(U,Z)$. Given a nondegenerate invariant
Hermitian form $h$ on $X$, the multiplicity form $h_V$ satisfies
$$
h(fv,gw)=h_V(f,g)\,a_V(v,w),
$$
where $a_V$ is a positive definite invariant form on $V$. Define $b_U$
in the same manner from a form $b$ on $Z$ and a positive definite
invariant form $a_U$ on $U$. Write $\operatorname{in}(d;A)$ for the
pair of maximal dimensions of positive and negative definite subspaces
of $A$ for a Hermitian form $d$. Order the pairs componentwise.

**Theorem.** The realization can be chosen independently of $h$.
For every $h$ as above there exists a nondegenerate invariant Hermitian
form $b$ on $Z$ such that the following holds for every shift $\Delta$.
If a Levi type $U$ of highest weight $\xi+\Delta$ occurs in $Z$ and
$\mu+\Delta$ is $K$-dominant, an ambient type $V$ of highest weight
$\mu+\Delta$ occurs in $X$, and for every such $V$ one has
$$
\operatorname{in}(b_U;M_Z(U))
 \leq\operatorname{in}(h_V;M_I(V))
 \leq\operatorname{in}(h_V;M_X(V)). \tag{1}
$$

## Compact multiplicities in the radical quotient

The following two lemmas describe the passage to the selected quotient.
The letters in the two lemmas and their application are local to this section.

**Lemma 1 (compact evaluation).** Let $T$ be a projective object of the category of algebraic Harish–Chandra pair modules, let $d:A\to B$ be a morphism, and let $\operatorname{ev}_{T,B}:\operatorname{Hom}(T,B)\otimes T\to B$ denote evaluation. Then
$$
\operatorname{im}\operatorname{ev}_{T,B}\subseteq\operatorname{im}d
\quad\Longleftrightarrow\quad
d_*:\operatorname{Hom}(T,A)\to\operatorname{Hom}(T,B)
\text{ is surjective},
$$
where $d_*$ is postcomposition by $d$.

**Proof.** Suppose the inclusion holds. For every morphism $f:T\to B$ and every $t\in T$, the vector $f(t)=\operatorname{ev}_{T,B}(f\otimes t)$ belongs to $\operatorname{im}d$. Therefore $f$ factors through the inclusion $\operatorname{im}d\hookrightarrow B$. Projectivity lifts the resulting morphism $T\to\operatorname{im}d$ through the epimorphism $A\to\operatorname{im}d$. Conversely, if every $f$ lifts, then each $f(t)$ belongs to $\operatorname{im}d$, and pure tensors span the domain of evaluation. This proves the [equivalence](../ClassicalFPP/ProjectiveCompactEvaluation.lean). $\square$

**Lemma 2 (descent to a quotient).** Let $\mathcal C$ be a preadditive category, let $T$ be projective, and write $u_*$ for postcomposition by a morphism $u$ on morphisms with domain $T$. Suppose that
$$
V_0 \xrightarrow{m} V_1 \xrightarrow{a} X
  \xleftarrow{i} S \xrightarrow{q} N
$$
are morphisms of $\mathcal C$, that $q$ is epic, that $m_*$ and $a_*$ are surjective, and that $i_*$ is injective. Let $E$ be a set with a distinguished element $0$ and let $f:E\to\operatorname{Hom}(T,V_0)$ be surjective with $f(0)=0$. Suppose that for every $\ell\in E$ and every $p:T\to S$,
$$
a m f(\ell)=i p \quad\text{and}\quad q p=0
\quad\Longrightarrow\quad \ell=0.
$$
Then $q_*:\operatorname{Hom}(T,S)\to\operatorname{Hom}(T,N)$ is bijective.

**Proof.** Projectivity of $T$ gives surjectivity. If $q p=0$, choose $\ell$ with $a m f(\ell)=i p$ by the three surjectivity assumptions. The implication gives $\ell=0$, whence $i p=0$. Injectivity of $i_*$ gives $p=0$. Since $q_*$ is additive, its kernel being zero proves [injectivity](../ClassicalFPP/ComparisonMultiplicityDescent.lean). $\square$

**Application to the compact layer.** In the [quotient by the radical](../ClassicalFPP/ComparisonRadicalQuotient.lean), restrict the morphisms to the compact pair and take $T$ to be a compact type of the prescribed shifted highest weight. Linear reductivity makes $T$ projective. Here $V_0$ is the compact induced module, $V_1$ and $X$ are the restrictions of the left and right induced modules, and $a$ is the comparison morphism. The map $m:V_0\to V_1$ is induced by inclusion of the compact inducing submodule. Let $i:S\hookrightarrow X$ denote the chosen submodule of the image of $a$, and let $q:S\to N$ be the quotient by the radical of the induced form on $S$. The [compact comparison](../ClassicalFPP/ComparisonBottomLayerMap.lean) makes both $m_*$ and $a_*$ bijective. Write $\mathfrak n$ for the opposite compact nilradical, $D_T=T/\mathfrak n T$ for its coinvariants, and $Z_{\mathrm{norm}}$ for the normalized inducing module. Let $E$ be the space of compact Levi intertwiners from $D_T$ to $\bigwedge^{\dim\mathfrak n}\mathfrak n\otimes Z_{\mathrm{norm}}$. The [compact multiplicity isomorphism](../ClassicalFPP/CompactBottomLayerLeviMultiplicity.lean) gives $f$. Let $s_T:D_T\to T$ be the [orthogonal section](../ClassicalFPP/CompactBottomLayerQuotientInvariant.lean) for a fixed positive invariant Hermitian form on $T$. The [tensor lift](../ClassicalFPP/ComparisonTensorLift.lean) gives a linear map $j:E\otimes D_T\to S$ with $qj$ injective. For $a m f(\ell)=i p$, compatibility of the bottom-layer maps gives
$$
i j(\ell\otimes t)=i p(s_T(t))\qquad(t\in D_T).
$$
Here $i$ is injective on vectors. Thus $q p=0$ implies $q j(\ell\otimes t)=0$ for every $t$, and hence $\ell\otimes t=0$. Evaluation gives $\ell(t)=0$ for every $t$. Thus Lemma 2 identifies the two multiplicity spaces before and after passage to the quotient.

## Proof of the theorem

**Proof.** The [right-hand correspondence](../SharedGK/LowestTypes/HCTheorem.lean#L62)
selects the Levi object and the simple subquotient. The comparison is
bijective on the compact intertwiner space from the prescribed lowest type.
By [`exists_left_image`](../SharedGK/BottomLayer/LeftCorrespondence.lean#L45) one can therefore take a left
realization with exactly the same image $I$ in $X$. The selection and
the passage to the left realization use no choice of $h$. The occurrence
assertion for dominant shifts is the occurrence part of
[`theorem23_left_signature`](../AlgebraicFPP.lean#L164).

Since $X$ is Hermitian, the [Hermitian correspondence](../AlgebraicFPP.lean#L107)
gives a nondegenerate invariant form $b_0$ on $Z$. For each matched
pair $U,V$ the [compact multiplicity bound](../AlgebraicFPP/HCMultiplicityBound.lean#L39)
and [the comparison of the two dimensions](../AlgebraicFPP/HCSelectedSourceFormComparison.lean#L189)
give the required surjectivity for the selected inclusion and bijectivity
for the selected quotient on intertwiners from $V$.
The compact evaluation and quotient arguments above describe why the
intertwiners survive passage to the nondegenerate quotient.

We specify the pairing used on these spaces. The
[Levi evaluation isomorphisms](../AlgebraicFPP/HCLeviMultiplicityTransfer.lean#L96)
identify $U$ with the compact coinvariant space of $V$ and $M_Z(U)$
with the corresponding space of Levi intertwiners into the normalized
coefficient tensored with the compact determinant line.
Under these identifications the coefficient pairing on pure tensors
is $b_0(fu,gw)$. A section of the quotient onto coinvariants gives a
linear injection $e:U\to V$. The
[comparison on tensors](../AlgebraicFPP/HCMultiplicityPairing.lean#L218)
and the [simultaneous choice of the quotient form](../AlgebraicFPP/HCComparisonImageBottomLayerPairing.lean#L300)
give a single nondegenerate invariant form $h_0$ on $X$.
For every matched pair there exist a linear map $j:M_Z(U)\to M_I(V)$
and a positive real number $c$ such that
$$
 h_0((jf)(eu),(jg)(ew))=c\,b_0(fu,gw)
$$
for all $f,g\in M_Z(U)$ and $u,w\in U$. This is the content of
[`exists_multiplicity_pairing`](../AlgebraicFPP/HCMultiplicitySignatures.lean#L60).

By [uniqueness of invariant forms on the simple module](../AlgebraicFPP/HCAlgebraicHermitianScalarUniqueness.lean#L91),
$h=t h_0$ for a nonzero real number $t$. Set $b=t b_0$.
Multiplying both sides of the last identity by $t$ leaves the positive
factor $c$ unchanged. Thus [one normalization](../AlgebraicFPP/HCMultiplicitySignatures.lean#L109)
works for every shift, including $\Delta=0$.

Fix $0\ne u\in U$ and set $w=u$. The factorization of the two forms gives
$$
h_V(jf,jg)=c\,\frac{a_U(u,u)}{a_V(eu,eu)}\,b_U(f,g).
$$
Since $e$ is injective, the coefficient of $b_U(f,g)$ is positive.
The map $j$ is therefore injective on every positive definite subspace and
on every negative definite subspace. Their images in $M_I(V)$ have the
same dimensions and signs. This proves the first inequality by
[`MultiplicityTransfer.indices`](../SharedGK/MultiplicitySpaces/MultiplicitySignatures.lean#L151). The inclusion of
$M_I(V)$ in $M_X(V)$ proves the second. No nondegeneracy of the
restriction to $M_I(V)$ is required. $\square$

The formal statements are [`theorem23_left_multiplicities`](../AlgebraicFPP.lean#L198) and
[`theorem23_multiplicity_signature`](../AlgebraicFPP.lean#L214). For the full parabolic
the [degree-zero identifications](../SharedGK/FullParabolic/README.md)
give equality by [`theorem23_identity_multiplicities`](../SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L157).

[All formulations](../AlgebraicFPP.lean) · [Verification](../verification/README.md#verification) · [Catalogue](README.md)
