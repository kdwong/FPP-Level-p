---
id: classical_fpp.section_four_central_contents
title: Signed contents and characters of the central datum
kind: proposition
status: proved
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
- ClassicalFPP.Section04
uses:
- classical_fpp.section_four_proofs
- classical_fpp.result_2_3
- classical_fpp.external_ordinary_induction_statement
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 13, supporting assertions for Lemma 4.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourCentralContents
  - ClassicalFPP.SectionFourCentralCharacters
  - ClassicalFPP.SectionFourCentralPartition
  - ClassicalFPP.SectionFourCentralExterior
  - ClassicalFPP.SectionFourCentralExteriorEmbedding
  - ClassicalFPP.SectionFourCentralCompactDefining
  - ClassicalFPP.SectionFourCentralCompactDifferential
  - ClassicalFPP.SectionFourCentralExteriorRational
  - ClassicalFPP.SectionFourCentralCompactSigns
  - ClassicalFPP.SectionFourCentralSelectedWeight
  - ClassicalFPP.RationalExteriorCharacters
  - ClassicalFPP.FiniteOrderPairCharacters
  - ClassicalFPP.SectionFourCentralRationalCharacters
  - ClassicalFPP.SectionFourCentralFineCharacters
  - ClassicalFPP.SectionFourCentralPrincipalSeries
  - ClassicalFPP.SectionFourCentralPlaneWeights
  - ClassicalFPP.CartanInducedRankOne
  - ClassicalFPP.RealMixedCartan
  - ClassicalFPP.SectionFourCentralMixedCartan
  - ClassicalFPP.SectionFourCentralSplitSpace
  - ClassicalFPP.SectionFourCentralSplitDimension
  - ClassicalFPP.SectionFourCentralCircle
  - ClassicalFPP.SectionFourCentralLineDatum
  - ClassicalFPP.ExternalRankOneDiscreteSeries
  - ClassicalFPP.RealSplitCentralizer
  - ClassicalFPP.SplitCompactCentralizer
  - ClassicalFPP.SplitAxisMultiplicities
  - ClassicalFPP.SplitDeterminantParameters
  declarations:
  - ClassicalFPP.SectionFour.centralWeight_signedContent
  - ClassicalFPP.SectionFour.central_normal_signedContent
  - ClassicalFPP.SectionFour.central_weight_and_contents
  - ClassicalFPP.SectionFour.exteriorLineSign_eigencharacter
  - ClassicalFPP.SectionFour.central_normal_original_partition
  - ClassicalFPP.SectionFour.centralSelectedLevi_lowestWeight_coordinates
  - ClassicalFPP.SectionFour.original_compact_exterior_rational_embedding
  - ClassicalFPP.SectionFour.original_compact_exterior_eigencharacter
  - ClassicalFPP.SectionFour.original_compact_exterior_highest_sign_character
  - ClassicalFPP.SectionFour.original_compact_central_fine_character
  - ClassicalFPP.SectionFour.central_fine_principal_series
  - ClassicalFPP.SectionFour.central_fine_principal_series_real_spectrum
  - ClassicalFPP.SectionFour.central_normal_paired_Cartan_weights
  - ClassicalFPP.SectionFour.central_normal_split_dimension
  - ClassicalFPP.SectionFour.central_normal_splitAlgebra_commutes
  - ClassicalFPP.SectionFour.centralCircle_real_split_frame
  - ClassicalFPP.SectionFour.central_lines_actual_principal_series
  - ClassicalFPP.SectionFour.central_lines_actual_real_spectrum
  - ClassicalFPP.OrdinaryInduction.rank_one_Cartan_induced_lowest_weights
  - ClassicalFPP.SectionFour.central_split_centralizer_regular
  - ClassicalFPP.OrdinaryInduction.split_compact_centralizer_iff
  - ClassicalFPP.SectionFour.centralSplitAxis_fiber_card
  - ClassicalFPP.SectionFour.central_split_parameter_trace_expansion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: The signed contents, content-factor ranks, original compact exterior realization, rational fine-character occurrence, and actual real split subalgebra of dimension s+j+b are proved. The selected inducing weight uses Theorem 2.3. The actual minimal real parabolic is constructed for the zero-content symplectic factor, and the prescribed representation has a canonical fine principal-series subquotient realization with the same absolute real spectrum, using the supplied SR–V Proposition 4.1(c). The paired compact circle normalization is proved. The rank-one algebraic discrete-series properties use an explicitly supplied rank-one specialization of SR–V Proposition 4.2. The full disconnected plane datum and the prescribed ordinary-induction quotient are proved in SectionFourLemma44Theorem under the existing Theorem 2.3 interface and the authorized reusable SRV/Langlands classification hypotheses.
---

# Signed contents and characters of the central datum

**Notation.** Let $\mu=(\mu_i)_{0\leq i<n}$ be a dominant integral weight of $U(n)$. Put $y_i=\mu_i+n-1-2i$, and let $M$ be the multiset of the absolute values $|y_i|$, counted with multiplicity. For $B\in\mathbb N$, define
$$
g_M(B)=\max\left(0,B-1-\#\{x\in M:x<B\}-\frac{\operatorname{mult}_M(B)-1}{2}\right),
$$
where the subtraction in $\operatorname{mult}_M(B)-1$ is truncated at zero when $B\notin M$. Write $c_i=\operatorname{sgn}(y_i)g_M(|y_i|)$.

**Proposition.** Suppose that $n=2s+j+b$ and
$$
\mu=(1^{s+j},0^b,(-1)^s).
$$
Then
$$
c_i=\begin{cases}
\frac12,&0\leq i<s,\\
0,&s\leq i<n-s,\\
-\frac12,&n-s\leq i<n.
\end{cases}
$$
For every dominant integral weight, restriction to the central interval of [Lemma 4.4](../../paper/04.md#result-4-4) preserves its signed contents. Consequently, the displayed formula applies to the central weight after the same choice of duality that gives its compact normal form.

**Proof.** If $i<s$, then $y_i=n-2i$ and $y_{n-1-i}=-y_i$. Precisely the $n-2i-2$ indices strictly between $i$ and $n-1-i$ have smaller absolute sites. Exactly two indices have absolute site $n-2i$. Therefore
$$
g_M(n-2i)=(n-2i)-1-(n-2i-2)-\frac12=\frac12.
$$

Suppose that an unmatched coordinate exists, and put $m=n-2s$. The largest unmatched absolute site is $B=m$ if $j>0$, and $B=m-1$ if $j=0$. If $j>0$, the $m-1$ subsequent unmatched indices have absolute sites strictly less than $B$. If $j=0$ and $m\geq2$, the $m-2=B-1$ interior unmatched indices have absolute sites strictly less than $B$. For $j=0$ and $m=1$, the unique unmatched site is zero. Thus $g_M(B)=0$ in every case. Monotonicity of the absolute contents on the absolute sites implies that every unmatched content vanishes. The negative paired contents follow from the mirrored-site identity above.

For a general central interval, its shifted sites agree with the original shifted sites at the retained positions. Every exterior absolute site is strictly larger than every retained absolute site. Exterior sites therefore contribute neither to the number of sites below a retained site nor to its multiplicity. This proves equality of the signed contents before and after restriction. Finally, duality sends $y_i$ to $-y_{n-1-i}$ and $c_i$ to $-c_{n-1-i}$. $\square$

**Proposition.** The zero-content factor of the displayed central normal form has rank $j+b$. If $s>0$, the unique nonzero absolute-content level is $1/2$, and its two signature rows both have length $s$. If $s=0$, no nonzero content level occurs.

**Proof.** Count the three intervals in the signed-content formula. $\square$

**Proposition.** Suppose that the original compact weight has at least one signed content of absolute value greater than $1/2$. Let $P$ and $Q$ denote the numbers of contents greater than $1/2$ and less than $-1/2$, respectively. Apply [Theorem 2.3](../../paper/02.md#result-2-3) to the original parabolic whose grading is $1$, $0$, or $-1$ according as the signed content belongs to the positive exterior, central, or negative exterior interval. Let $\zeta$ be the lowest compact weight of the resulting selected inducing representation. On the retained original indices,
$$
\zeta_{P+i}=\mu_{P+i}-(P-Q)=\mu_i^0.
$$

**Proof.** The lowest-weight correspondence gives $\mu=\zeta+2\rho(\mathfrak u\cap\mathfrak p)$. On each central index, the coefficient of $2\rho(\mathfrak u\cap\mathfrak p)$ is the number of positive exterior axes minus the number of negative exterior axes, namely $P-Q$. The common determinant twist has zero differential on these indices. Evaluating the weight correspondence proves the asserted identity. $\square$

**Proposition.** Let $I$ be a finite ordered set, let $D=\{\pm1\}^I$ act diagonally on $\mathbb C^I$, and let $k\in\mathbb N$. For a subset $S\subseteq I$ with $|S|=k$, define
$$
\chi_S(\varepsilon)=\prod_{i\in S}\varepsilon_i.
$$
If a character $\chi:D\to\mathbb C^\times$ occurs in $\bigwedge^k\mathbb C^I$, then there is a unique subset $S\subseteq I$ with $|S|=k$ such that $\chi=\chi_S$.

**Proof.** Let $v\ne0$ satisfy $\varepsilon v=\chi(\varepsilon)v$ for every $\varepsilon\in D$. Expand $v$ in the ordered exterior basis $(e_S)_{|S|=k}$ and choose a nonzero coefficient $a_S$. The coefficient of $e_S$ in the eigenvector identity gives
$$
\chi_S(\varepsilon)a_S=\chi(\varepsilon)a_S.
$$
Since $a_S\ne0$, the characters agree. If $S\ne T$, a sign change at a coordinate in the symmetric difference of $S$ and $T$ distinguishes $\chi_S$ and $\chi_T$. This proves uniqueness. $\square$

**Proposition.** Let $r=j+b>0$, and let $V_\delta$ be an original irreducible compact type of highest weight $(1^j,0^b)$. There is an injective equivariant map
$$
V_\delta\longrightarrow\bigwedge^j\mathbb C^r.
$$
Every coordinate-sign character occurring in $V_\delta$ is therefore a product of exactly $j$ distinct coordinate signs. Moreover the character indexed by the first $j$ coordinates occurs in $V_\delta$.

**Proof.** The ordered exterior basis vector indexed by the first $j$ coordinates is nonzero, has diagonal weight $(1^j,0^b)$, and is annihilated by every strictly upper matrix unit. The highest-weight presentation gives an injective infinitesimal intertwiner carrying a highest vector of $V_\delta$ to this exterior vector. The defining exterior representation is constructed over the original compact coordinate algebra, and its differential is the original general linear matrix action. Infinitesimal equivariance therefore gives equivariance for the original compact representation. The preceding proposition classifies every character in the image. Equivariance and injectivity also show that the chosen highest vector itself has the character indexed by the first $j$ coordinates. $\square$

**Proposition.** Let $r=j+b>0$, and let $\delta$ be the prescribed original compact type of highest weight $(1^j,0^b)$. Let $\pi:\mathbb C[K]\to\mathbb C[T]$ be restriction to the actual diagonal sign subgroup $T=\{\pm1\}^r$, and let $c_i\in\mathbb C[T]$ be its $i$-th coordinate character. If $d_\delta$ denotes the rational coaction of $\delta$, then there exists $v\ne0$ such that
$$
(1\otimes\pi)d_\delta(v)=v\otimes\prod_{i=1}^{j}c_i.
$$

**Proof.** Restriction sends the native defining compact matrix to $\operatorname{diag}(c_1,\ldots,c_r)$. The coaction on a wedge of character vectors has the product character. Apply this identity to the first $j$ defining basis vectors, and use the injective rational exterior map and its nonzero highest-vector preimage. Injectivity is retained after tensoring over $\mathbb C$, so the resulting coaction identity holds in the original compact type. $\square$

**Corollary.** Suppose that $r=j+b>0$ and that $Y$ is an irreducible original $\operatorname{Sp}(2r,\mathbb R)$ Harish–Chandra module with the prescribed lowest compact type $\delta$ of highest weight $(1^j,0^b)$. Assume the separately stated SR–V [Proposition 4.1(c)](https://arxiv.org/pdf/math/9811189#page=22). Then there is an actual split parameter $\nu$ such that the same $Y$ is a subquotient of normalized ordinary induction from $\prod_{i=1}^{j}c_i\otimes\nu$ along the actual minimal real parabolic, with Harish–Chandra parameter $(0,\nu)$. If the infinitesimal character of $Y$ is real, the split coordinates may be taken real and their absolute multiset equals the absolute multiset of the prescribed infinitesimal parameter.

**Proof.** The signed-content formula with $s=0$ gives $\lambda_a(1^j,0^b)=0$. The preceding proposition proves occurrence of the required character. Its square is one, so its infinitesimal differential vanishes. It therefore defines a one-dimensional fine representation of the compact inducing Cartan. The original minimal real parabolic, its finite compact subgroup, the modular half-density, and the split character family are constructed in the zero-factor results. Their compact restriction is the preceding diagonal sign restriction. Apply the supplied principal-series existence assertion to this character and this same $Y$. The real-spectrum conclusion follows from the symplectic central-character comparison. $\square$

The minimal-parabolic structural data in this corollary are constructed. The corollary supplies neither the $D_2$ planes nor the full assertion of [Lemma 4.4](../../paper/04.md#result-4-4).

**Proposition.** In the central normal form, let $H_i$ denote the original compact Cartan direction with coordinate $1$ at $i$, coordinate $-1$ at the mirrored position $n-1-i$, and zero elsewhere. For every $0\leq i<s$,
$$
\mu(H_i)=2,\qquad \lambda_a(\mu)(H_i)=1.
$$

**Proof.** The two compact coordinates are $1$ and $-1$, and the corresponding signed contents are $1/2$ and $-1/2$. Evaluation on $H_i$ subtracts the mirrored coordinate from the first coordinate. $\square$

**Notation.** Let $B$ be the real permutation matrix exchanging each of the first $s$ axes with its mirrored last axis and fixing the remaining axes. For a real diagonal matrix $D$ constant on each paired set, put
$$
S=\frac1{\sqrt2}\begin{pmatrix}I&-B\\ B&I\end{pmatrix},\qquad
A_D=\begin{pmatrix}0&DB\\ DB&0\end{pmatrix},\qquad
J_\Lambda=\begin{pmatrix}0&-\Lambda\\ \Lambda&0\end{pmatrix},
$$
where $\Lambda$ is the diagonal matrix of the signed contents.

**Proposition.** The matrix $S$ is a real orthogonal symplectic matrix, and
$$
S\begin{pmatrix}D&0\\0&-D\end{pmatrix}S^{-1}=A_D,\qquad [J_\Lambda,A_D]=0.
$$
The matrices $A_D$ form an abelian real Lie subalgebra of dimension $n-s=s+j+b$. Every $A_D$ is symmetric.

**Proof.** The identities $B^t=B$, $B^2=I$, $BD=DB$, and $B\Lambda=-\Lambda B$ give the displayed formulas by block multiplication. The map $D\mapsto A_D$ is linear and injective, since multiplication by $B$ is invertible. Restriction of the diagonal coefficients to the first $n-s$ axes is a linear isomorphism from the space of coefficients constant on each paired set onto $\mathbb R^{n-s}$. This proves the dimension assertion. The same identities show $A_D^t=A_D$ and $[A_D,A_E]=0$ for all such $D,E$. $\square$

**Proposition.** For $0\leq i<s$, let $L_i$ be diagonal with entries $1$ at $i$, $-1$ at its mirror, and zero elsewhere. The original paired compact Cartan direction is exactly $\sqrt{-1}\otimes J_{L_i}$. Moreover
$$
S^{-1}J_{L_i}S=\begin{pmatrix}-L_iB&0\\0&-L_iB\end{pmatrix}.
$$

**Proof.** The original native compact Cartan coordinates send its two basis directions to the two corresponding diagonal matrix units. Their difference is therefore the native parameter with coefficients $L_i$. The definition of that parameter is $\sqrt{-1}$ times the original real rotation $J_{L_i}$. The conjugation formula follows by block multiplication from $BL_i=-L_iB$. $\square$

The positive and negative normalized compact-Cartan cohomological inductions for $\operatorname{Sp}(2,\mathbb R)$ are defined as actual representations. The separately supplied rank-one specialization of SR–V [Proposition 4.2](https://arxiv.org/pdf/math/9811189#page=23) gives their irreducibility, Harish–Chandra properties, infinitesimal parameters $1$ and $-1$, and lowest circle weights $2$ and $-2$. The full disconnected $\operatorname{GL}(2,\mathbb R)$ plane representation and its prescribed ordinary-induction comparison are established in the complete proof [of Lemma 4.4](../../lemma44-statement.md), using the explicitly authorized linear discrete-series classification.

**Proposition.** There is a positive diagonal $D_0$ constant on each paired set whose full real matrix centralizer equals the common centralizer of every $\operatorname{diag}(D,-D)$ with $D$ constant on the paired sets. Its positive joint eigenspaces have dimension two on the $s$ paired sets and dimension one on the remaining $j+b$ axes.

**Proof.** Order the paired and unpaired sets by their first representative, indexed by $0\leq q<n-s$, and give the $q$-th set coefficient $n-s-q$. These coefficients are positive and distinct. Equality of two signed coefficients therefore forces the same sign and the same paired or unpaired set. The entrywise commutation equation with $\operatorname{diag}(D_0,-D_0)$ forces every matrix entry between distinct signed sets to vanish; this is exactly the condition for commuting with every such $D$. Each of the first $s$ sets consists of a representative and its distinct mirror, and every subsequent set is a singleton. $\square$

**Proposition.** Let $R$ be any commutative real algebra, let $d_i>0$, and put $D=\operatorname{diag}(d_i)$. A matrix $M$ over $R$ is symplectic, orthogonal, and commutes with $\operatorname{diag}(D,-D)$ if and only if
$$
M=\begin{pmatrix}A&0\\0&A\end{pmatrix},\qquad A^tA=I,\qquad AD=DA.
$$

**Proof.** In either off-diagonal block, commutation gives $(d_i+d_j)M_{ij}=0$. The nonzero real scalar $d_i+d_j$ is invertible on every real algebra, so both off-diagonal blocks vanish. Write the two remaining blocks as $A,E$. Orthogonality gives $A^tA=I$, and the symplectic equation gives $A^tE=I$. Since $AA^t=I$, multiplication by $A$ yields $E=A$. The remaining commutation equation is $AD=DA$. Conversely, these three displayed equations give all the required matrix identities by block multiplication. $\square$

**Proposition.** Let $H_q$ be the actual real split direction with coefficient one on the $q$-th joint positive eigenspace and zero on all the others. For a complex-valued real-linear continuous differential $\nu$, put
$$
x_q=\begin{cases}\nu(H_q)/2,&q<s,\\ \nu(H_q),&q\geq s.\end{cases}
$$
For every split diagonal direction $D$, the same differential satisfies
$$
\nu(D)=\sum_q x_q\operatorname{tr}(D|_{E_q}),
$$
where $E_q$ is the actual $q$-th positive joint eigenspace. No nonvanishing condition on $\nu(H_q)$ is required.

**Proof.** The functions defining the $H_q$ form a basis of the real split subspace. On $E_q$, the diagonal action is scalar and its trace is twice that scalar when $q<s$, and once that scalar otherwise. Expanding $D$ in this basis proves the identity. $\square$

The proof invokes [Theorem 2.3](../../paper/02.md#result-2-3). The classification assertions of SR–V Propositions 4.1(c) and 4.2 remain hypotheses.
