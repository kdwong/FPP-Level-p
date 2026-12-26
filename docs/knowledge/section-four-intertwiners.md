# Intertwining operators in Propositions 4.5 and 4.10

## Normalized induction and the parameter zero

Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=\mathrm U(n)$. We work with Harish–Chandra modules. If $P=LN$ is a real parabolic subgroup, write $I_P^G(\sigma,\nu)$ for normalized parabolic induction of the Levi representation $\sigma$ twisted by the character of differential $\nu$. With the chosen normalization the differential on the inducing space includes the term $\frac12\operatorname{tr}(\operatorname{ad}(X)|_{\mathfrak n})$. Write $\varepsilon_P$ for evaluation at the identity.

In Proposition 4.5 a fine flag determines $P$, and the equalities among the real exponents determine a coarser flag with parabolic $P_c=L_cN_c$. The relative induction is
$$
U_0=I_{P\cap L_c}^{L_c}(\sigma,0).
$$
The zero refers to the relative continuous parameter. The outer continuous parameter can be nonzero. In the line case $\sigma$ is a product of sign and trivial characters of the real lines. In the mixed case the coefficient also contains the prescribed discrete series of the real planes, of least absolute circle weight $2$.

**Theorem (relative decompositions in Proposition 4.5).** In each of the line and mixed cases there are an integer $d\geq 0$, irreducible tempered modules $U_1,\ldots,U_d$ for $L_c$, and an isomorphism
$$
 U_0\simeq\bigoplus_{j=1}^d U_j.
$$
No multiplicity bound on the entire direct sum is needed.

**Proof.** In the line case the distinct signed grades have one-dimensional eigenspaces. The compact coefficient is the character $\prod_{i\in S}\operatorname{sgn}(x_i)$ for the prescribed set $S$ of sign lines. Its infinitesimal action on the split torus is zero. In the mixed case use the tensor of these line characters and the plane representations $D_2$. Here $D_k$, $k\geq 2$, denotes the discrete series of $\mathrm{GL}(2,\mathbb R)$ with trivial positive central character and circle weights $\pm(k+2j)$ for $j\geq 0$. For the weights and discrete-series range see [Casselman, §2, Proposition 2.1](https://www.math.ubc.ca/~cass/research/pdf/Classical-lecture.pdf#page=6). The component of determinant $-1$ interchanges the two series for the connected subgroup. Thus the two strings together give the representation of the full group, as in [Lee, §2.3, Theorem 2.9](https://seewoo5.github.io/math-notes/number-theory/automorphic_form_GL2/AutomorphicFormGL2.pdf#page=17).

The [tensor realization](../../lean/ClassicalFPP/OrdinaryDiscretePlaneTensor.lean) specifies the action on every basis vector. The [change of frame](../../lean/ClassicalFPP/SectionFourPlaneDiscreteFrame.lean) identifies the full compact groups and gives a bijective Lie algebra homomorphism on the fine Levi. The two inner parabolics are given by intersection with $L_c$, and their projections are the restrictions of the fine projections. In both cases the relative character is trivial on the compact group and its differential is zero. This verifies the hypotheses of the [commuting algebra theorem](../../lean/ClassicalFPP/SplitTemperedInduction.lean) in the [register of external results](paper/admissions.md#intertwining-operators-in-propositions-45-and-410).

Every submodule therefore splits and the endomorphism algebra is finite-dimensional. For a nontrivial splitting, the endomorphisms of either summand extend by zero into a proper subspace of this algebra. Induction on its dimension gives a finite direct sum of irreducible modules. Their temperedness follows from unitary induction of the discrete datum at zero. The formal decomposition records the finite sum and irreducibility. The positive image theorem takes the realization as a summand of this particular induction as its temperedness hypothesis. $\square$

[Line decomposition](../../lean/ClassicalFPP/SectionFourZeroPrincipalStages.lean#L512) · [Mixed decomposition](../../lean/ClassicalFPP/SectionFourProposition45PlaneInputs.lean#L176) · [Discrete coefficients](../../lean/ClassicalFPP/SplitDiscreteSeries.lean)

### A second criterion for finite decomposition

The following criterion explains the roles of admissibility and unitarity independently of the commuting algebra theorem.

**Proposition 1.** Let $U$ be a module for a Harish–Chandra pair whose compact coordinate algebra is separated by its complex points. Suppose that $U$ has a positive definite invariant Hermitian form, is finitely generated over the enveloping algebra and has finite compact multiplicities. Then $U$ is a finite direct sum of irreducible pair modules.

**Proof.** Let $Y\subseteq U$ be a pair submodule and $x\in U$. Choose a finite-dimensional compact submodule $T$ containing $x$. The image of evaluation at $x$ on $\operatorname{Hom}_{K}(T,Y)$ is finite-dimensional by admissibility, and is therefore contained in a finite-dimensional compact submodule $S\subseteq Y$. If $S'\subseteq Y$ is any finite-dimensional compact submodule containing $S$, the orthogonal projection onto $S'$ commutes with the compact action by invariance and uniqueness. Its value at $x$ thus belongs to $S$, and equals the projection of $x$ onto $S$. Taking $S'$ to contain any given vector of $Y$ proves that the error is orthogonal to all of $Y$. Uniqueness and infinitesimal invariance show that this projection is a pair morphism. Hence every inclusion splits.

Choose a finite set of enveloping-algebra generators and a finite-dimensional compact submodule containing each generator. Restriction to these submodules embeds the commuting algebra into a finite direct sum of compact multiplicity spaces. If $U=Y\oplus Z$ with both summands nonzero, extension by zero embeds the endomorphism algebra of each summand as a proper subspace of the endomorphism algebra of $U$. Induction on the dimension of the latter algebra proves the assertion. $\square$

[Finite endomorphism algebra and direct sums](../../lean/ClassicalFPP/UnitaryPairDecomposition.lean) · [Orthogonal projections](../../lean/ClassicalFPP/UnitaryPairProjection.lean) · [Compact admissibility](../../lean/ClassicalFPP/SectionFourInducedAdmissibility.lean) · [Both relative inductions](../../lean/ClassicalFPP/SectionFourStageDecomposition.lean)

For the line case, Frobenius evaluation embeds every compact multiplicity space into the maps from a finite-dimensional representation to the one-dimensional inducing character. For the mixed case the same evaluation embeds it into the corresponding multiplicity space of the inducing coefficient.

**Lemma.** The tensor of the degree-two discrete series on the planes and the given line characters has finite compact multiplicities.

**Proof.** For each plane $i$, take the point $x_i$ of the complexified compact group which is $\operatorname{diag}(2,2^{-1})$ in the isotropic coordinates of plane $i$ and the identity in every other factor. The [factor point construction](../../lean/ClassicalFPP/SectionFourCentralOrdinaryInducingPoints.lean) gives these points and their action on the inducing tensor. Write $b_u$ for the basis vector indexed by $u=((\epsilon_i,m_i))_i$ with $\epsilon_i\in\{1,-1\}$ and $m_i\in\mathbb N$. Then
$$
 x_i b_u=2^{\epsilon_i(2+2m_i)}b_u.
$$
These simultaneous eigenvalues distinguish the basis vectors. Let $V$ be any finite-dimensional compact representation. For a compact intertwiner $f$ from $V$ to the tensor, the coordinate $b_u^*\circ f$, if nonzero, is an eigenvector of the transpose of $x_i|_V$ with eigenvalue $2^{\epsilon_i(2+2m_i)}$ for every $i$. Each transpose has a finite spectrum. Consequently a fixed finite set of coordinates suffices for all $f$. Mapping $f$ to these coordinates embeds the multiplicity space into a finite sum of copies of $V^*$. $\square$

[Diagonal point argument](../../lean/ClassicalFPP/SectionFourPlaneCompactPoints.lean) · [Infinitesimal criterion for arbitrary positive least weights](../../lean/ClassicalFPP/SectionFourPlaneTensorAdmissible.lean)

Let $E$ identify the original coefficient with the coefficient in the chosen split flag, and let $\kappa$ denote the corresponding isomorphism on compact points in the reverse direction. The [compact identifications in the mixed flag calculation](../../lean/ClassicalFPP/SectionFourProposition45PlaneRay.lean#L618) satisfy $E(\kappa(q)z)=qE(z)$. Taking $q=\kappa^{-1}(x_i)$ transfers each of the diagonal actions above. Frobenius evaluation now gives [finite compact multiplicities for the relative mixed induction](../../lean/ClassicalFPP/SectionFourMixedStageAdmissible.lean).

## Normalized operators

For two associated flags $a,b$, let $A_{b\mid a}(\nu)$ denote the intertwiner from $I_a(\sigma,\nu)$ to $I_b(\sigma,\nu)$. A crossed root is a root whose sign changes from positive for $a$ to negative for $b$. In the [line case](../../lean/ClassicalFPP/SectionFourProposition45LineSetup.lean#L348) the relative operator preserves inducing evaluation on the specified lowest rotation weight. In the [mixed case](../../lean/ClassicalFPP/SectionFourProposition45PlaneInputs.lean#L242) the relative comparison on the indicated lowest spaces holds up to a nonzero scalar. For a crossing of two lines the space has rotation weight $0$ or $1$, according to the product of the two signs. For a crossing of a degree-two discrete plane and a line the comparison is on the extremal weight $2$ in compact representations with all the relevant weights between $-2$ and $2$. The closed forward cone consists of the parameters $\nu$ for which $\langle\nu,\alpha^\vee\rangle\geq0$ for every crossed root $\alpha$, with $\alpha^\vee$ the corresponding coroot. The required identities include
$$
 A_{a\mid a}(\nu)=1,\qquad
 A_{c\mid a}(\nu)= A_{c\mid b}(\nu) A_{b\mid a}(\nu)
$$
whenever the displayed operators are regular. Under the compact identifications preserving $\varepsilon$, the operator must be unchanged when the parameters of all crossed roots are unchanged. At the opposite parabolic one also needs the positive Langlands image assertion on each selected tempered summand. The image must be admissible and irreducible. The source must have a lowest compact type, every lowest compact type must occur in the image, and every irreducible quotient of the source must have the same kernel as the operator.

**Theorem (normalized families in Proposition 4.5).** For both inducing coefficients, normalized intertwining operators with the preceding properties exist for every pair of associated flags and every real parameter in its closed forward cone.

**Proof.** Index the signed axes by $i$ and write $\bar i$ for the underlying unsigned axis. For $u\in\mathbb R^n$ put $w_u(+k)=u_k$ and $w_u(-k)=-u_k$. If $w_a(i)<w_a(j)$ and $w_b(j)<w_b(i)$, the crossed coroot has value
$$
 c_{ij}(u)=\frac{w_u(j)-w_u(i)}{1+\mathbf 1_{\bar i=\bar j}}.
$$
The denominator is $2$ for a long root and $1$ otherwise. Thus the weak signed comparisons are exactly the nonnegative coroot inequalities. Since all flags have the same equality classes, a comparison reversed from the first to the third flag reverses in one of the two intervening comparisons. This proves transitivity of the forward relation.

In the fixed split frame the character has differential $\sum_i u_i X_{ii}$ on the first half of the symplectic basis. On a block with common exponent $t$ this is $t\operatorname{tr}X$, with the sign changed on the dual block. The normalization by the half-trace of the radical is already included in induction. Each [associated realization](../../lean/ClassicalFPP/SplitFlagSeries.lean) identifies the original coefficient on both the Lie algebra and the compact group. The [general standard integral theorem](../../lean/ClassicalFPP/SplitKnappSteinValues.lean) therefore applies. For the analytic assertions we use the following precise conventions.

* For a strictly positive crossing use [Harish-Chandra's convergence theorem, Wan, Proposition 2.6.1](https://sites.rutgers.edu/chen-wan/wp-content/uploads/sites/518/2020/08/Thesis.pdf#page=30). On a rank-one positive chamber the normalizing scalar has neither zero nor pole by [Arthur, Theorem 2.1 (R7)](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=11). An integral on the open cell is nonzero, as is seen by taking a smooth section supported on that cell whose restriction there is a compactly supported scalar function of integral one times a nonzero inducing vector. Continuity and density of the compact-finite sections give nonvanishing on the Harish–Chandra module.
* For a crossing at zero use [Knapp–Stein II, Proposition 8.5(ii,v)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=44) on the relative rank-one factor. A common central twist leaves this comparison unchanged. Composition and restriction in stages are [Arthur, Theorem 2.1 (R2), (R3)](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10). Factorization gives a regular value on the entire closed forward cone. This argument uses no inverse at a singular positive value.
* The compact functions are compared before translating by a Weyl representative. On a real root the normalization fixes degree $0$ in the even case and both degrees $1,-1$ in the odd case. The two odd integrals have the same scalar because their difference has odd integrand, as in [Adams–van Leeuwen–Trapa–Vogan, proof of Proposition 10.7(5), pp. 62–63](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=62). A plane of least degree $k$ and a line first occur in the $\mathrm{SO}(3)$-type of degree $k$, since the degree-$j$ type has circle weights $-j,\ldots,j$. Choose the scalar on this lowest type by [Proposition 14.2](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=84). For each oriented rank-one factor the scalar change is reciprocal for the opposite orientation. Hence on composition the factors at a repeated crossing cancel. This fixes the scalar convention without changing the product law.

In the line case the half-turn acts on the character by the product of the relevant signs. This identifies the required degree as $0$ or $1$. In the mixed case the [plane rotation in the split frame](../../lean/ClassicalFPP/SectionFourFramePlaneRotation.lean) has isotropic eigenvalues $2$ and $2^{-1}$ and is the identity on the other blocks. Among the types with all circle degrees of absolute value at most two, only degree two can contain $D_2$ on restriction. This gives the specified compact comparisons. Evaluation at the identity and all its compact translates separate vectors, so the identities on evaluations give the [operator identities and restriction in stages](../../lean/ClassicalFPP/SplitKnappSteinFamily.lean).

For the opposite flag first group equal signed exponents. The comparison inside this Levi is unitary. The remaining real exponent pairs strictly positively with every coroot of the nilradical. The corresponding integral commutes with the embeddings of the individual inducing summands. For each $U_j$ the corresponding [positive intertwiner](../../lean/ClassicalFPP/SplitPositiveImage.lean) is nonzero, and its target embeds into the full opposite induction. This last embedding preserves the kernel and the compact types in the image. More precisely, let $F_\nu$ denote the outer normalized induction and let $\iota_j:U_j\hookrightarrow U_0$ be the $j$th inclusion. Under induction in stages, the map
$$
 A_{\bar P\mid P}(\nu)\circ F_\nu(\iota_j)
$$
has irreducible image and the kernel of the Langlands quotient of $F_\nu(U_j)$. This proves the [positive image assertion on each summand](../../lean/ClassicalFPP/SplitKnappSteinLongImage.lean). $\square$

[Line family](../../lean/ClassicalFPP/SectionFourProposition45LineSetup.lean#L348) · [Mixed family](../../lean/ClassicalFPP/SectionFourProposition45PlaneInputs.lean#L242) · [Application in Proposition 4.5](../../lean/ClassicalFPP/SectionFourProposition45Proof.lean#L1261)

### Comparison criteria

**Proposition 2.** Suppose that the flags have the same equalities among the signed coordinates. The relation of nonnegative parameter on every crossed root is transitive. For operators satisfying the composition law on this relation, compact invariance follows from compact invariance for pairs of flags which admit no intermediate flag for which both sets of crossings are proper subsets of the initial set of crossings.

**Proof.** If two coordinates reverse order between $a$ and $c$, their order at $b$ agrees with exactly one endpoint, since the coordinates are distinct at all three flags. Hence they reverse order between $a$ and $b$ or between $b$ and $c$. This proves transitivity. For compact invariance, induct on the number of ordered pairs of coordinates reversing order. Whenever an intermediate flag as in the statement exists, equality of the crossed parameters for the initial pair implies equality for each of the two shorter pairs. Compose the two comparison identities using the same compact identification at the intermediate flag. The composition law gives the desired identity. $\square$

**Corollary.** Fix a family of test vectors $z_j(a)$ at each flag $a$. Suppose that the values on these vectors determine each forward intertwining map and that for every pair admitting no intermediate flag as in Proposition 2 there is an intertwiner carrying all $z_j(a)$ to $z_j(b)$. Then these elementary operators extend uniquely to a normalized family on the closed forward cones.

**Proof.** The induction in Proposition 2 constructs a composite carrying each $z_j(a)$ to $z_j(b)$. Any two such composites agree on the determining vectors, so they agree everywhere. The identity map and the two sides of the composition law agree on these same vectors. $\square$

The existence of such determining vectors in a given representation is a hypothesis of this criterion. In particular, multiplicity one of a single compact type need not imply this hypothesis at a singular parameter.

[Extension from elementary operators](../../lean/ClassicalFPP/SplitFlagOperatorExtension.lean) · [Positive cones and compact comparisons](../../lean/ClassicalFPP/SplitFlagKnappSteinComposition.lean) · [Both flag inductions](../../lean/ClassicalFPP/SectionFourFlagCompactComparison.lean)

**Corollary (induction in stages).** Fix a coarser Levi $L$ and a normalized outer induction functor $G$. Index the fine flags refining this parabolic by $a$, and write $X_a$ for their induced modules. For each $a$ let a nonempty collection of isomorphisms $e_a:X_a\to G(U_a)$ be specified. Suppose that for every elementary pair $a,b$ as in Proposition 2 and every choice of the two isomorphisms there is a relative intertwiner $T_{b\mid a}:U_a\to U_b$ such that
$$
 e_b A_{b\mid a}=G(T_{b\mid a})e_a.
$$
Then the same identity holds for a suitable relative intertwiner for every pair in the forward cone.

**Proof.** Induct on the number of crossings. When an intermediate flag $c$ exists, choose one of its isomorphisms and use it in both shorter comparisons. The induction hypothesis and functoriality give
$$
 e_b A_{b\mid a}=e_b A_{b\mid c} A_{c\mid a}
  =G(T_{b\mid c})G(T_{c\mid a})e_a
  =G(T_{b\mid c}T_{c\mid a})e_a.
$$
The elementary case is the hypothesis. $\square$

[Induced comparisons on the common Levi](../../lean/ClassicalFPP/SplitFlagInductionInStages.lean)

**Proposition 3.** Let $A:X\to W$ be a nonzero pair morphism. Suppose that $x$ generates $X$ and that $Ax$ lies in every nonzero pair submodule of $W$. Then $\operatorname{im} A$ is irreducible. Every compact type admitting a copy containing a generating vector of $X$ occurs in this image.

**Proof.** A nonzero submodule of the image contains $Ax$ and hence contains the image of the submodule generated by $x$. It therefore equals the image. The restriction of $A$ to any generating copy of a compact type is nonzero, since otherwise $A$ would vanish on $X$. $\square$

For a linearly reductive compact group, two irreducible quotients retaining the same multiplicity-one compact type have equal kernels. This gives the uniqueness clause of the positive image theorem under the generation and submodule hypotheses above, provided a generating lowest type has multiplicity one. The occurrence of all lowest types follows when each has a generating copy. If the opposite induction has several summands, the submodule hypothesis is tested inside the corresponding opposite summand. The [inclusion of that summand](../../lean/ClassicalFPP/SectionThreeAlgebraicTemperedSelection.lean#L343) preserves the image assertion.

[Irreducibility and the quotient kernel](../../lean/ClassicalFPP/PositiveIntertwinerImage.lean)

### Rank one

Let $a\in\{0,1\}$ be the parity of the inducing character. In the compact realization of the algebraic principal series of $\mathrm{SL}_2(\mathbb R)$ let $e_r$, $r\in\mathbb Z$, be the vector of circle weight $a+2r$ with inducing evaluation $1$. The space is the algebraic direct sum of these lines. In the compact Cartan and root coordinates of [the rank-one calculation](../../lean/ClassicalFPP/SectionFourTrivialAlgebraicRankOne.lean), the actions at parameter $z\in\mathbb C$ are
$$
 H e_r=(a+2r)e_r,\qquad
 E_z e_r=\frac{z+a+2r+1}{2}e_{r+1},\qquad
 F_z e_r=\frac{z-a-2r+1}{2}e_{r-1}.
$$

**Proposition (normalized rank-one operator).** For each integer $d\geq 0$, put $f_0(z)=-1$ and $f_d(z)=(d-z)/(d+z)$ if $d>0$. For $n\geq 0$ set
$$
 c_n(z)=\prod_{i=0}^{n-1} f_{1+a+2i}(z),\qquad
 c_{-n}(z)=\prod_{i=0}^{n-1} f_{1-a+2i}(z).
$$
If $\operatorname{Re} z\geq 0$, the operator $T_a(z)e_r=c_r(z)e_r$ intertwines the actions at $z$ and $-z$ and fixes $e_0$. Each coefficient is analytic at every such $z$. For $z>0$ real the normalization determines the operator uniquely. Whenever all denominators with $d>0$ in the two products are nonzero at both $z$ and $-z$, one has $T_a(-z)T_a(z)=1$.

**Proof.** The denominators for $d>0$ have positive real part on the indicated half-plane. The value $f_0=-1$ removes the singularity at zero. The product formulas give
$$
 (z+a+2r+1)c_{r+1}(z)=(-z+a+2r+1)c_r(z)
$$
for every integer $r$, including $r=-1$ in the odd case. This is the intertwining identity for $E$. The same equality with $r$ replaced by $r-1$ gives the identity for $F$. The operator commutes with $H$ since it is diagonal. For positive real $z$ the successive raising coefficients from $e_0$ towards positive indices and lowering coefficients towards negative indices are nonzero. Hence $e_0$ generates the source. Finally, $f_d(z)f_d(-z)=1$ wherever both factors are regular. $\square$

**Proposition (images and decomposition at zero).** For $u>0$ real, $\operatorname{im} T_a(u)$ is irreducible. At $u=0$ the even series is irreducible and $T_0(0)=1$. The odd series at $0$ is the direct sum
$$
 \bigoplus_{r\geq 0}\mathbb C e_r \ \oplus\
 \bigoplus_{r<0}\mathbb C e_r
$$
of two irreducible modules. On these modules $T_1(0)$ acts by $1$ and $-1$, respectively.

**Proof.** Every nonzero invariant subspace contains some $e_r$. Indeed, a nonzero vector has finite support, and applying $H-(a+2s)$ removes a chosen weight $a+2s$ without annihilating any other weight. In the series at $-u$ with $u>0$ the coefficients of $F_{-u}$ for $r>0$ and of $E_{-u}$ for $r<0$ never vanish. Every nonzero invariant subspace therefore contains $e_0$. Proposition 3, with the same argument for these three generators, proves simplicity of the image. The same proof works for the even series at $u=0$. In the odd series at zero precisely the two transitions between $e_0$ and $e_{-1}$ vanish. Each half is invariant and every weight within it generates that half. The eigenvalues at zero follow from the products. $\square$

[All compact weights and the composition identity](../../lean/ClassicalFPP/SectionFourRankOneNormalized.lean) · [Irreducible images and the two limits](../../lean/ClassicalFPP/SectionFourRankOneImages.lean)

The [identity-normalized basis](../../lean/ClassicalFPP/SectionFourRankOneOrdinaryCompactBasis.lean) transfers this formula to the compact spaces of the original rank-one inductions. The [transport calculation](../../lean/ClassicalFPP/SectionFourRankOneTransport.lean) proves compact equivariance. For Lie equivariance one must identify the compact Cartan element and check that evaluation on the two upper triangular algebras has differentials $(1+z)X_{11}$ and $(1-z)X_{11}$ in the same $\mathfrak{sl}_2$ coordinates. These are explicit hypotheses of the [ordinary rank-one assertion](../../lean/ClassicalFPP/SectionFourRankOneOrdinaryOperator.lean). In particular the rank-one calculation alone does not identify the operators on an arbitrary relative Levi. The displayed rank-one formula uses a Weyl identification. In the odd case translation by a representative of the reflection gives opposite factors on the two fine weights. This accounts for the sign on the weight $-1$ after normalizing the weight $1$. The preceding flag comparisons take place before this translation.

## The enlarged inducing datum

In Proposition 4.10 let $v\geq 0$ be the deformation parameter. Write $B(v)$ for the initial change of parabolic inside the moving Levi after outer induction, and $A_1(v),\ldots,A_N(v)$ for the successive changes of flag. The long product is $A_N(v)\cdots A_1(v)B(v)$. For $N=0$ it is $B(v)$. On this ordered sequence, every forward comparison is determined by composition, including at singular parameters. The rank-one comparison for a relative operator $T$ and the induced operator $A$ is the equality $R' A=T R$, where $R$ and $R'$ are the source and target restrictions to the wall Levi.

**Definition.** Write $\varepsilon_-$ and $\varepsilon_+$ for the two inducing evaluations on the relative standard modules at a wall. A relative intertwiner $T$ has the prescribed lowest normalization if
$$
  \varepsilon_+(Tu)=\varepsilon_-(u)
$$
on the following spaces, according to the kind of wall.

* At a [crossing of two real lines](../../lean/ClassicalFPP/SectionFourTrivialPrescribedTwoLineInjectivity.lean), the moving line has parity $A-1$ in the enlarged tensor, where $A=m+1$. The rotation weight is $0$ for equal parities and $1$ for opposite parities.
* At a [crossing of a line and a plane](../../lean/ClassicalFPP/SectionFourTrivialPlaneLowestNormalization.lean), let $k$ be the least absolute circle weight of the discrete series on that plane. The equality is imposed on every copy of the irreducible representation of the compact $\mathfrak{sl}_2$ of highest weight $2k$.
* At the [symplectic end](../../lean/ClassicalFPP/SectionFourTrivialEndLowestNormalization.lean), let $m$ be the symplectic rank before adjoining the moving line. The relevant $\mathrm U(m+1)$-type is $\det^{m+1}\otimes(\mathbb C^{m+1})^*$. This follows from the [compact action in the defining coordinates](../../lean/ClassicalFPP/SectionFourTrivialEndNativeTypes.lean).

**Lemma.** Let $L$ be a common wall Levi, let $F$ denote normalized outer induction with a fixed character, and let $e:X\simeq F(U)$ and $e':X'\simeq F(U')$ be the induction-in-stages isomorphisms. Write $\varepsilon_U$ and $\varepsilon_{U'}$ for the outer inducing evaluations. Assume that $R=\varepsilon_U e$ and $R'=\varepsilon_{U'}e'$. For every relative morphism $T:U\to U'$ the morphism
$$
 A=(e')^{-1}F(T)e
$$
satisfies $R'A=TR$.

**Proof.** Naturality of evaluation gives $\varepsilon_{U'}F(T)=T\varepsilon_U$. Composing with $e$ on the right proves the asserted identity. $\square$

**Corollary.** For the flags of Proposition 4.10 both the initial restriction to the moving Levi and the restrictions at every subsequent wall agree with the corresponding outer evaluations after induction in stages. Consequently each relative intertwiner induces an ambient intertwiner satisfying the prescribed restriction identity.

**Proof.** The difference between an element of the fine parabolic algebra and the lift of its Levi projection belongs to the nilradical of the fine parabolic. The inducing character vanishes there, since this difference belongs to the derived algebra. With zero additional outer character this gives the identity of differentials required for normalized induction in stages. The two restrictions agree after the fine inducing evaluation by the defining identity of the induction-in-stages isomorphism. The translates of the fine evaluation by compact points of $L$ separate vectors of the relative induction. Equivariance thus gives equality of the restrictions. Apply the preceding lemma. $\square$

[Induction in stages](../../lean/ClassicalFPP/SectionFourWallInduction.lean) · [Moving Levi](../../lean/ClassicalFPP/SectionFourIntermediateOperatorLift.lean) · [Each wall](../../lean/ClassicalFPP/SectionFourPrescribedOperatorLifts.lean) · [Ambient operators](../../lean/ClassicalFPP/SectionFourPrescribedRelativeOperators.lean)

The prescribed data also require a surjection from the initial standard module onto $Q(v)$ and irreducibility of the selected long image containing the specified compact type $\delta$. Occurrence of $\delta$ in an abstract irreducible $Q(v)$ does not supply that surjection. Identification with the long image uses the two quotient maps and compact multiplicity one.

**Example.** The occurrence condition alone cannot replace the prescribed quotient in Proposition 4.10. Take $G=\mathrm{Sp}(2,\mathbb R)$, one moving trivial line, no planes, no sign lines, and residual symplectic rank $m=0$. Take the trivial representation of the rank-zero factor. Let the single inducing exponent be $2$, and take the lower and upper separation bounds to be $0$ and $2$. The strict gap condition is $0+1<2$. The enlarged compact weight is $\eta=(0)$, since the trivial line contributes $(m+1)-1$. Take ambient weight $\mu=(0)$ and plateau length $p=0$. The sole shifted site is zero, so both exterior index sets are empty. The plateau conditions and the shift equality hold.

Take $\delta$ to be the trivial character of $\mathrm U(1)$ and $Q(v)=\mathbf 1$ for every $v\geq0$. These representations are irreducible with finite compact multiplicities and contain $\delta$. If the prescribed intertwining data existed, the sign conclusion of Proposition 4.10 would give a Hermitian form $F$ on $Q(0)$ and vectors $u,v$ with $F(u,u)>0>F(v,v)$. But $u\ne0$ and $\dim Q(0)=1$, so $v=zu$ for some $z\in\mathbb C$. This gives $F(v,v)=|z|^2F(u,u)\geq0$, a contradiction. Thus proving the existence of the prescribed operators for an arbitrary family satisfying the occurrence condition is impossible. One needs a relation between $Q(v)$ and the inducing datum.

[The trivial family](../../lean/ClassicalFPP/SectionFourTrivialQuotientExample.lean#L84) · [The inducing datum and failure of the prescribed hypothesis](../../lean/ClassicalFPP/SectionFourTrivialQuotientExample.lean#L187) · [One-dimensional obstruction](../../lean/ClassicalFPP/SectionFourPrescribedQuotientObstruction.lean)

**Proposition 4.** Suppose that $q:X\twoheadrightarrow Q$ is a morphism of pair modules, $Q$ is irreducible, and $A:X\to W$ is nonzero. If $\ker q\subseteq\ker A$, there is a unique isomorphism $\operatorname{im} A\to Q$ identifying the map to the image with $q$.

**Proof.** The image $q(\ker A)$ is a submodule of $Q$. If it equals $Q$, then $X=\ker A+\ker q=\ker A$, contradicting $A\ne 0$. Hence $q(\ker A)=0$, so the two kernels coincide. The asserted isomorphism and its uniqueness follow from the quotient property. $\square$

**Corollary.** Fix a separated ordering of the walls in Proposition 4.10. Let $X(v)$ be the initial standard module and $Y(v)$ the final standard module. Assume that one has a relative intertwiner on the moving Levi at zero and relative intertwiners with the stated lowest normalizations at each wall for all $v\geq 0$. Twist the initial intertwiner by the common determinant character at $v$. Write $A(v):X(v)\to Y(v)$ for the product of the ambient operators obtained above.

1. Suppose $q_v:X(v)\twoheadrightarrow Q(v)$ is a quotient onto an irreducible module containing $\delta$, that $A(v)\ne 0$ and that $\ker q_v\subseteq\ker A(v)$ for all $v$. Then the prescribed intertwining data exist for this ordering and this family $Q$.
2. Suppose instead that, for every $v$, there exists a vector $x_v$ in a copy of $\delta$ generating $X(v)$ such that $A(v)x_v$ is nonzero and lies in every nonzero submodule of $Y(v)$. Then the prescribed intertwining data exist with $Q(v)=\operatorname{im}A(v)$. If $Y(0)$ has finite compact multiplicities, so does $Q(0)$.

**Proof.** Assign the ordered product of the intervening operators to each forward pair and the identity to each repeated flag. Associativity gives the composition identity. The preceding corollary supplies the comparison at each step. In the first case apply Proposition 4 to $q_v$ and $A(v)$. In the second case apply Proposition 3 and use the canonical surjection onto the image. Compact multiplicities of a submodule are bounded by those of the ambient module. $\square$

In each case the remaining numerical, inducing, compact weight and finiteness hypotheses of Proposition 4.10 give its two signs by the [deformation and horizontal strip argument](../../lean/ClassicalFPP/SectionFourTrivialLineDeformation.lean). The second criterion need not apply to the full standard module when the relative tempered induction is reducible.

[Quotient comparison on the ray](../../lean/ClassicalFPP/SectionFourDeformationByFactors.lean) · [Forward composition](../../lean/ClassicalFPP/AlgebraicKnappSteinChain.lean) · [Construction from individual factors](../../lean/ClassicalFPP/SectionFourPrescribedChain.lean) · [Signs for a prescribed quotient](../../lean/ClassicalFPP/SectionFourTrivialLineOfRelativeOperators.lean) · [Signs on the long image](../../lean/ClassicalFPP/SectionFourChosenLongImage.lean) · [Exact prescribed hypotheses](../../lean/ClassicalFPP/SectionFourTrivialPrescribedKnappSteinData.lean)

### Selection and comparison along the ray

Let $H_m$ be the scalar holomorphic discrete series of $\mathrm{Sp}(2m,\mathbb R)$ with lowest $\mathrm U(m)$-type $\det^A$, where $A=m+1$, and set $H_0=\mathbf 1$. The coefficient is the tensor product of $H_m$, the plane series $D_{k_i}$ with $k_i\geq 2$, the sign lines of parity $A$, and the remaining lines of parity $A-1$. A line of parity $a$ carries $\operatorname{sgn}^a$. Thus a line called trivial before the common parity shift has parity $A-1$ in this tensor.

Use the dominant representative $|t_i|$ of each real exponent. For a nonempty set $S$ of moving lines of parity $A-1$, add $v\geq 0$ to their exponents. Denote the corresponding ordered standard module by $X(v)$. The [choice of order](../../lean/ClassicalFPP/SectionFourDominantPlateauParameters.lean) refines strict inequalities at zero and separates the steps of the change of flag. Equal exponents are left equal. This specifies the source of the quotient map, including when signed parameters were used to state bounds. The comparison of orders below applies to refinements of this weak order.

**Theorem (prescribed family in Proposition 4.10).** Let $0\leq\ell$, $\ell+1<h$ and $m\leq\ell$. Assume that each moving exponent is at least $h$, each fixed line exponent has absolute value at most $\ell$, and $|t_i|+(k_i-1)/2\leq\ell$ on each plane. Let $\delta$ be the compact type of highest weight
$$
 \eta=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R)
$$
in dominant order, where $R,j,b$ count planes and lines of the two parities. Suppose $q_0:X(0)\twoheadrightarrow Q_0$ is an irreducible quotient with lowest compact type $\delta$. Then there are quotient maps $q_v:X(v)\twoheadrightarrow Q(v)$ for all $v\geq0$, with $Q(0)=Q_0$, each $Q(v)$ irreducible and admissible with lowest type $\delta$. The initial relative operator, its determinant twists and all subsequent normalized wall operators satisfy the prescribed comparison and composition identities. For their long product $A(v)$ one has
$$
 \ker A(v)=\ker q_v,\qquad \operatorname{im} A(v)\simeq Q(v).
$$
If $\delta$ is lowest already in $X(0)$, such an initial quotient exists.

**Proof.** Let $c$ be the signed exponent vector at zero and $z$ the vector of slopes. The strict separation gives $z_i<z_j\Rightarrow c_i<c_j$. Equal entries of $c$ therefore have equal slopes, and $c_i<c_j$ implies $z_i\leq z_j$. Hence the equality classes and the strict order of $c+vz$ are constant on the closed ray. The [ordered flag construction](../../lean/ClassicalFPP/SectionFourOrderedWallParameters.lean) separates the wall times by a change of the auxiliary grading. Only equal slopes occur in the first comparison. Each subsequent comparison crosses a strict slope inequality. For a moving exponent $x$, a second moving exponent $x'$, a fixed line exponent $y$ and a plane exponent $t_i$, the bounds give
$$
 x+v>A,\qquad x+v\pm y>1,\qquad
 x+v\pm t_i>\frac{k_i+1}{2},\qquad x+x'+2v>1 .
$$
Indeed $x+v\geq h>\ell+1$ and $|t_i|\leq\ell-(k_i-1)/2$. These inequalities hold at $v=0$. They give the required [regularity on the ordered flags](../../lean/ClassicalFPP/SectionFourPrescribedRegularity.lean).

Let $L_c$ be the common zero Levi, namely the Levi defined by the equality classes of $c$. The preceding relative decomposition applies to this discrete tensor since $A>m$ and each $k_i\geq2$. Denote by $F_v$ normalized outer induction from $L_c$ with the real character determined by $c+vz$. [Induction in stages](../../lean/ClassicalFPP/SectionFourPrescribedZeroStage.lean) gives $X(v)\simeq\bigoplus_i F_v(U_i)$. A nonzero restriction of $q_0$ to a summand is surjective. By the positive image theorem its kernel is the kernel of the long operator on that summand and the lowest types of the summand survive. Thus $\delta$ is lowest in this summand. Conversely, when $\delta$ is lowest in $X(0)$, choose a summand containing it and take its positive image. This proves [existence at zero](../../lean/ClassicalFPP/SectionFourEnlargedLanglandsQuotient.lean).

Changing the outer split character leaves each compact restriction fixed. Thus $\delta$ remains lowest on the chosen summand. Use its positive image for $v>0$ and retain $Q_0$ at zero. By Lemma 4.7 the multiplicity of $\delta$ in $X(v)$ is one. Complete reducibility for the compact group therefore selects a unique index $i$ independent of $v$. An irreducible quotient retaining $\delta$ must vanish on every other summand, since a nonzero restriction would be surjective. Let $P_v$ be the endomorphism of $X(v)$ induced by projection onto $U_i$, and let $J(v)$ denote the unprojected long integral. We have proved
$$
 q_v P_v=q_v,\qquad J(v)P_v\ne0,\qquad
 \ker(J(v)P_v)=\ker q_v .
$$
This is the [comparison on the selected summand](../../lean/ClassicalFPP/SectionFourPrescribedLongImage.lean#L124). It places no simplicity requirement on the full image of $J(v)$.

Project before the first comparison. The zero Levi is contained in the moving Levi. Surjectivity of compact evaluation and the compatibility of the two restrictions give [descent of the projector](../../lean/ClassicalFPP/SectionFourMovingProjection.lean). The crossed differences in this first comparison are independent of $v$. On the moving block the change of differential is $v\operatorname{tr}$, so the initial relative intertwiner at $v$ is the [twist of the one at zero](../../lean/ClassicalFPP/SectionFourTwistedInitialRestriction.lean#L122) by $|\det|^v$.

Every subsequent relative operator is nonzero by the product law and $J(v)P_v\ne0$. Its two parabolics are opposite inside the wall Levi, with the [same strictly positive relative parameter](../../lean/ClassicalFPP/SplitRelativeExponents.lean). For two lines the smallest absolute degree of the prescribed parity is $0$ or $1$. For a plane and a line the least degree is $k_i$. At the symplectic end the first $m$ entries of a possible highest weight $\lambda$ are at least $A$ by interlacing. The squared norm used to compare compact types is
$$
 \sum_{j=0}^m (\lambda_{j+1}+m-2j)^2 .
$$
The row $(A^m,A-1)$ minimizes the first $m$ terms separately and its final shifted entry vanishes. Its last coordinate has the required parity. These [least-degree inequalities](../../lean/ClassicalFPP/SplitActiveDegrees.lean) and the [relative scalar theorem](../../lean/ClassicalFPP/SplitLowestScalar.lean) give a nonzero scalar on each indicated compact type. Divide both the relative and ambient maps by that scalar. This [normalization](../../lean/ClassicalFPP/SectionFourEnlargedRelativeNormalization.lean#L102) preserves the restriction identity. The resulting ordered product is a nonzero scalar multiple of $J(v)P_v$, so its image is the prescribed quotient. $\square$

[Prescribed operators for given quotient maps](../../lean/ClassicalFPP/SectionFourEnlargedIntertwiners.lean#L105) · [Construction from the initial quotient](../../lean/ClassicalFPP/SectionFourEnlargedLanglandsQuotient.lean#L129) · [Proposition 4.10](../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L131) · [Existence](../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L145)

**Proposition (independence of the order).** For each $v\geq0$, let $\pi:X(v)\twoheadrightarrow Y$ be any irreducible quotient in which $\delta$ occurs. There is a unique isomorphism $f:Q(v)\xrightarrow{\sim} Y$ such that $f q_v=\pi$. Furthermore, the same family $Q(v)$ admits the prescribed intertwiners for every positive injective grading of the inducing blocks which refines the strict order of the signed exponents on the ray, and for every separated wall sequence associated to that grading.

**Proof.** By Lemma 4.7, the $\delta$-isotypic component of $X(v)$ is a single copy of $\delta$. Complete reducibility for the compact group implies that $q_v$ and $\pi$ both restrict to isomorphisms on that component. If $\pi(\ker q_v)$ were nonzero, irreducibility would give $\pi(\ker q_v)=Y$. Lifting a copy of $\delta$ through this surjection would place the unique copy of $\delta$ in $\ker q_v$, a contradiction. Thus $\pi$ factors through $q_v$. The resulting nonzero map between irreducibles is an isomorphism and is unique by surjectivity of $q_v$.

Let $d,d'$ be two such gradings, and let $X_d(v),X_{d'}(v)$ denote the resulting standard modules. The compact and infinitesimal actions on the inducing tensor agree under the [identification of the blocks](../../lean/ClassicalFPP/SectionFourReorderedCoefficient.lean). Indeed, the two projections of a common compact point give the same line entries, the same plane matrices in isotropic coordinates and the same residual matrix. Restriction of a common Lie algebra element gives equality on the same blocks. The determinant characters give the same exponent vector in both orders. Every root crossed in changing from $d$ to $d'$ has coroot value zero, since a strict inequality must hold in both orders. The normalized comparisons in the two directions are therefore regular, and their composites are the respective identities. Composing the quotient maps with these [isomorphisms](../../lean/ClassicalFPP/SectionFourOrderedStandardEquivalence.lean) gives quotient maps in the new order. Apply the preceding construction to these maps and the given separated sequence. $\square$

[All compatible orders](../../lean/ClassicalFPP/SectionFourAllOrderedIntertwiners.lean) · [Family and quotient comparison](../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L85)

**Corollary.** Under the plateau and ambient weight hypotheses of Proposition 4.10, the residual quotient $Q_0$ has opposite signs on $\delta$ and a constituent of $\delta\otimes\operatorname{Sym}^2$ whose highest weight is obtained by adding a horizontal two-strip. Restoring the shift gives a horizontal two-strip in the ambient row.

**Proof.** Apply the [deformation and strip theorem](../../lean/ClassicalFPP/SectionFourTrivialLineDeformation.lean) to the family just constructed. The conclusion involves only $Q(0)=Q_0$. For the [application to the original module](../../lean/ClassicalFPP/SectionFourPlateauDeformation.lean#L96), the ordinary correspondence supplies an irreducible quotient map from the dominant standard module to the retained representation. Its specified lowest type gives the hypothesis at zero. The [transfer of signs](../../lean/ClassicalFPP/SectionFourPlateauTransfer.lean) uses the placement of the retained weight in the ambient row. $\square$

**Scope.** The [five general results](paper/admissions.md#intertwining-operators-in-propositions-45-and-410) are external assumptions. The four specializations in Proposition 4.5 and the prescribed family in Proposition 4.10 have been deduced from them. The selection of the ordinary inducing datum in Proposition 4.5 still uses the stated bottom-layer, classification and unitary hypotheses. The [conclusion of Section 4](../../lean/ClassicalFPP/SectionFourConclusion.lean#L48) constructs the enlarged induction and treats both orientations using the stated hypotheses on fine parameters, the holomorphic discrete series, ordinary correspondence and signature transfer.
