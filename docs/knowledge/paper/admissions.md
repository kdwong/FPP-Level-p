# Assumptions and references

The twelve entries below give nineteen external assumptions. The [classical reduction](../../../lean/AlgebraicFPP/ClassicalReferences.lean) uses eighteen. Entry 12(c) is used only in the separate proof of Proposition 9.2 in real dimension two. Letters distinguish assumptions with different Lean statements. Each entry links to the statement, its [printed type](../../../lean/verification/axiom-statements.txt) and the [deduction from the cited results](Justification.md).

| Result | External assumptions | Additional hypotheses from §7 |
| --- | ---: | ---: |
| [Integral projection, §§6.2–6.3](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) | 4 | 0 |
| [Theorem 1.1 for the quaternionic special linear case, §9.2](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L100) | 3 | 0 |
| [Proposition 9.2 for the full real group in dimension two](../../../lean/AlgebraicFPP/RealTwoProposition.lean#L55) | 2 | 0 |
| [Theorem 1.1 for the real special linear case, §9.3](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L47) | 3 | 0 |
| [Theorem 1.1, classical reduction](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L77) | 18 | 3 |
| [Corollary 10.2, product deduction](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L88) | 18 | 3 |

The [dependency table](dependence.md#which-assumptions-are-used) excludes the three logical axioms of Lean. The last two statements are conditional on the [three genuine hypotheses](#the-three-hypotheses-of-section-7). The [proof of Theorem 2.3](../../../lean/verification/README.md) is independent of all nineteen assumptions. The [index by manuscript application](cited-results.md) also records citations used in intermediate arguments.

**Notation.** Let $`G`$ be a real reductive group with maximal compact subgroup $`K`$ and complexified Cartan decomposition $`\mathfrak g=\mathfrak k\oplus\mathfrak p`$. All modules are Harish–Chandra modules unless specified otherwise. All parabolic inductions are normalized. For a compact type $`\tau`$ and a module $`X`$, write $`X(\tau)`$ for the full $`\tau`$-isotypic subspace. A lowest type minimizes $`\|\mu+2\rho_c\|^2`$ over the occurring dominant highest weights $`\mu`$, where $`\rho_c`$ is half the sum of the positive compact roots. Write
$$
 X_{\leq\mathfrak p}=
 \sum_{\mu\ {\rm lowest}}\left(X(V_\mu)+
 \sum_{\tau\subset V_\mu\otimes\mathfrak p} X(\tau)\right).
$$
The **first-level assertion** is that a nonzero invariant Hermitian form on a simple module takes both signs on $`X_{\leq\mathfrak p}`$ if the dominant real infinitesimal character $`\Lambda`$ has $`\langle\Lambda,\alpha^\vee\rangle>1`$ for some simple root $`\alpha`$ and the module has no realization by weakly good cohomological induction from a proper $`\theta`$-stable parabolic. See the [left-induction formulation](../../../lean/AlgebraicFPP/LeftMain.lean#L40).

## I. Real forms and cohomological induction

### 1. Classical real forms

**Statement.** Let $`\mathfrak g_0`$ be a finite-dimensional simple real Lie algebra with simple complexification of type $`A,B,C`$ or $`D`$. Then $`\mathfrak g_0`$ is compact or is isomorphic to one of
$$
 \mathfrak{sl}(n,\mathbb R),\quad \mathfrak{su}^*(2n),\quad \mathfrak{su}(p,q),\quad
 \mathfrak{so}(p,q),\quad \mathfrak{so}^*(2n),\quad
 \mathfrak{sp}(2n,\mathbb R),\quad \mathfrak{sp}(p,q).
$$
Here $`2n`$ is the dimension of the defining real representation in the split symplectic case. The alternatives may coincide in small ranks.

**References.**

- [Knapp, *Representation Theory of Semisimple Groups*, I.1 and Appendix C, pp. 713–718](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=12) for the list and coordinates. For the classification argument see [Knapp, *Lie Groups Beyond an Introduction*, §§VI.9–10, Theorems 6.88 and 6.96 and the enumeration beginning on p. 413](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=427).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L35 "ClassicalFPP.ABPTV.External.real_forms") · [Statement](../../../lean/AlgebraicFPP/ClassicalMatrixRealForms.lean#L58) · [Printed type](../../../lean/verification/axiom-statements.txt#L19) · [Justification](Justification.md#real-forms)

### 2. The good range

**Statement.** Let $`\mathfrak q=\mathfrak l\oplus\mathfrak u`$ be a $`\theta`$-stable parabolic in the connected compact setting of the [statement](../../../lean/AlgebraicFPP/ClassicalLeftInduction.lean#L20). Put $`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. If $`Z`$ is an irreducible inducing module of infinitesimal character $`\xi`$ and
$$
 \operatorname{Re}\langle\xi+\rho(\mathfrak u),\alpha^\vee\rangle>0
 \qquad(\alpha\in\Delta(\mathfrak u)),
$$
then normalized left cohomological induction in degree $`S`$ is nonzero and irreducible. Here $`\rho(\mathfrak u)`$ is half the sum of the roots in the nilradical. The inequalities are strict.

**References.**

- [Knapp–Vogan, *Cohomological Induction and Unitary Representations*, Theorem 0.50](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=32).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L13 "ClassicalFPP.ABPTV.External.good_range") · [Statement](../../../lean/AlgebraicFPP/ClassicalLeftInduction.lean#L20) · [Printed type](../../../lean/verification/axiom-statements.txt#L18) · [Justification](Justification.md#good-range)

## II. Complex and unitary groups

### 3. The complex classical case and its spherical specialization

**(a) Statement.** The first-level assertion holds when the simple real Lie algebra of $`G`$ is a complex simple classical algebra regarded as real. The compact pair is that of the given group.

**References.**

- [Dong–Wong, *Vogan’s FPP conjecture for complex Lie groups*, Conjecture 2.7 and its proof in §4](https://arxiv.org/pdf/2407.16512#page=11).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L38 "ClassicalFPP.ABPTV.External.complex_classical") · [Statement](../../../lean/AlgebraicFPP/ClassicalCases.lean#L27) · [Printed type](../../../lean/verification/axiom-statements.txt#L20) · [Justification](Justification.md#complex-parameters)

**(b) Statement.** Let $`J`$ be an irreducible spherical Hermitian module for $`\mathrm{GL}(s,\mathbb C)`$, with invariant form positive on the fixed line. Write $`\xi_1\geq\cdots\geq\xi_s`$ for the real parameter of the first complex summand, with $`\xi_{s+1-i}=-\xi_i`$. If $`\xi_i-\xi_{i+1}>1`$ for some $`1\leq i<s`$, the form is negative on a nonzero vector of the traceless adjoint isotypic space. The noncompact scalar direction is omitted in this compact type.

**References.**

- [Dong–Wong, *Vogan’s FPP conjecture for complex Lie groups*, Conjecture 2.7 and its proof in §4](https://arxiv.org/pdf/2407.16512#page=11).
- See the spherical case on p. 11 of the preprint, which invokes [BC05, Lemma 3.3] and [BC09, Lemma 3.2].

**Lean.** [External assumption](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L15 "ClassicalFPP.SectionNine.External.complex_spherical") · [Statement](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean#L51) · [Printed type](../../../lean/verification/axiom-statements.txt#L15) · [Justification](Justification.md#complex-parameters)

### 4. Unitary groups

**Statement.** For $`p+q>0`$ the first-level assertion for $`U(p,q)`$ holds in each scalar degree occurring over $`SU(p,q)`$ in the [scalar-circle construction](../../../lean/AlgebraicFPP/UnitaryDegrees.lean#L28). The scalar degree is the exponent of the character of the central circle. The hypothesis fixes the degree throughout the comparison.

**References.**

- [Wong, *On some conjectures of the unitary dual of $`U(p,q)`$*, §§6–7, Lemma 7.2 and the proof of Conjecture 2.15, pp. 36–37](https://doi.org/10.1016/j.aim.2024.109584).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L42 "ClassicalFPP.ABPTV.External.unitary_degrees") · [Statement](../../../lean/AlgebraicFPP/UnitaryDegrees.lean#L28) · [Printed type](../../../lean/verification/axiom-statements.txt#L23) · [Justification](Justification.md#the-scalar-circle)

## III. Hermitian forms and ordinary parameters

### 5. The Cartan involution

**Statement.** In the connected signature pairs of §6, a simple module with real infinitesimal character admits a nonzero invariant Hermitian form if and only if there is a complex-linear $`K`$-equivariant involution $`T`$ satisfying $`T(Xv)=\theta(X)T(v)`$ for every $`X\in\mathfrak g`$ and every vector $`v`$. Here $`\theta`$ denotes the Cartan involution.

**References.**

- [Davis–Mason-Brown, *The FPP conjecture for real reductive groups*, Lemma 2.4](https://arxiv.org/pdf/2411.01372#page=7).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L21 "ClassicalFPP.SectionSix.External.hermitian_involution") · [Statement](../../../lean/AlgebraicFPP/IntegralInvolutiveCriterion.lean#L20) · [Printed type](../../../lean/verification/axiom-statements.txt#L1) · [Justification](Justification.md#the-cartan-involution)

### 6. Fine types and ordinary induction

A fine compact type of the inducing Levi is the type appearing in the fine-parameter correspondence of Salamanca-Riba–Vogan, §4. The correspondence fixes the compact type and the continuous parameter together.

**(a) Statement.** For the zero and central split symplectic data in §4, the specified lowest type has the fine ordinary Langlands realization of Propositions 4.1–4.2 and Theorem 4.3. The discrete constituents on the real plane factors are classified by their least absolute circle degrees and the prescribed central character. The three specializations are stated separately in the linked definition.

**References.**

- [Salamanca-Riba–Vogan, *On the classification of unitary representations of reductive Lie groups*, Propositions 4.1(c), 4.2 and Theorem 4.3, pp. 1088–1090](https://arxiv.org/pdf/math/9811189#page=22).
- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).
- [Knapp, *Representation Theory of Semisimple Groups*, Chapters VI, XII and XV](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=8) for discrete series and lowest compact types.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L59 "ClassicalFPP.ABPTV.External.symplectic_classification") · [Statement](../../../lean/ClassicalFPP/ExternalSymplecticClassification.lean#L31) · [Printed type](../../../lean/verification/axiom-statements.txt#L27) · [Justification](Justification.md#fine-parameters)

**(b) Statement.** For the corresponding split symplectic module, fix the residual discrete series. Suppose that the plane degrees $`k_i\geq2`$ and their real twists, and the real-line signs and their twists, agree with the fine datum as multisets of pairs. The module is an irreducible quotient of the normalized ordinary standard module in every compatible dominant order.

**References.**

- [Salamanca-Riba–Vogan, *On the classification of unitary representations of reductive Lie groups*, Propositions 4.1(c), 4.2 and Theorem 4.3, pp. 1088–1090](https://arxiv.org/pdf/math/9811189#page=22).
- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L63 "ClassicalFPP.ABPTV.External.split_correspondence") · [Statement](../../../lean/ClassicalFPP/ExternalSymplecticParameters.lean#L196) · [Printed type](../../../lean/verification/axiom-statements.txt#L28) · [Justification](Justification.md#fine-parameters)

**(c) Statement.** For the projected factor with trivial common full rotation in §6, suppose the lowest type is $`\mathbf1\boxtimes V_\lambda`$ and the matched parameter has the form in [Lemma 6.3](../../../paper/FPP_Classical.pdf#page=40). Write $`\lambda=(\ell_1,\ldots,\ell_r,1^j,0,\ldots,0)`$ with $`\ell_a\geq2`$. There are an inducing frame and a subset $`S`$ of $`j`$ of the $`f>0`$ remaining real lines such that the given module is a quotient of the ordinary induction with coefficient
$$
 \bigboxtimes_{a=1}^r D_{\ell_a}|\det|^{y_a}
 \ \boxtimes\ \bigboxtimes_{i=1}^f\operatorname{sgn}^{\mathbf1_S(i)}|\cdot|^{x_i}
 \ \boxtimes\ \mathbf1.
$$
Here $`D_\ell`$ is the relative discrete series of $`\mathrm{GL}(2,\mathbb R)`$ of least absolute circle degree $`\ell`$ and trivial positive scalar character. The final factor is the trivial representation of the compact orthogonal remainder. Each exponent belongs to its specified plane or line.

**References.**

- [Salamanca-Riba–Vogan, *On the classification of unitary representations of reductive Lie groups*, Propositions 4.1(c), 4.2 and Theorem 4.3, pp. 1088–1090](https://arxiv.org/pdf/math/9811189#page=22).
- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L25 "ClassicalFPP.SectionSix.External.ordinary_quotient") · [Statement](../../../lean/AlgebraicFPP/IntegralParameterCorrespondence.lean#L52) · [Printed type](../../../lean/verification/axiom-statements.txt#L2) · [Justification](Justification.md#the-retained-orthogonal-factor)

### 7. Quaternionic symplectic parameters

**Statement.** For the fine data of §5 the corresponding irreducible $`\mathrm{Sp}(p,q)`$-module is a subquotient of an ordinary induction in some chamber with the prescribed residual discrete series and multiset of pairs $`(k_i,x_i)`$. The coefficient of a quaternionic line is $`\operatorname{Sym}^{k_i}(\mathbb C^2)\operatorname{Nrd}^{x_i}`$, with $`\operatorname{Nrd}`$ the reduced norm. Zero exponents are allowed in the enlarged discrete datum.

**References.**

- [Li–Paul–Tan–Zhu, *The explicit duality correspondence*, §2.2, (2.9), Definition 2.10 and (2.11), pp. 76–77](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=6).
- See also [the degree convention in (5.7), pp. 90–91](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=20).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L72 "ClassicalFPP.ABPTV.External.symplectic_correspondence") · [Statement](../../../lean/ClassicalFPP/ExternalQuaternionicParameters.lean#L73) · [Printed type](../../../lean/verification/axiom-statements.txt#L31) · [Justification](Justification.md#quaternionic-parameters)

## IV. Associated parabolics and tempered summands

### 8. Normalized standard intertwining operators

Let $`P,Q`$ be parabolics with common Levi and let $`\nu`$ denote the continuous parameter. A root crossed from $`P`$ to $`Q`$ is positive for $`P`$ and negative for $`Q`$. The **closed forward cone** consists of parameters satisfying $`\operatorname{Re}\langle\nu,\alpha^\vee\rangle\geq0`$ on the crossed roots. Write $`A_{Q|P}(\nu)`$ for the normalized intertwiner. Use the compact realization with the inducing spaces identified. The common requirements are regular values on the closed forward cone, dependence on the crossed parameters in the compact realization, and the identities
$$
 A_{P|P}=1,\qquad A_{R|Q}A_{Q|P}=A_{R|P}
$$
at common regular values. The following three statements specify the restrictions needed in the three families.

**(a) Statement.** For a split symplectic flag family with full compact image and discrete coefficients modulo the split center, there are such values. At a common intermediate Levi the operators act on the inducing values. The circle and three-dimensional restrictions use the agreed lowest degrees. For opposite parabolics, first compare in the zero Levi and then restrict the positive operator to the chosen irreducible summand.

**References.**

- [Knapp–Stein, *Intertwining operators for semisimple groups, II*, Theorem 6.6, Proposition 7.5 and (7.10), Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27).
- [Arthur, *Intertwining operators and residues I*, Theorem 2.1, (R2)–(R4), (R6)–(R7), pp. 28–29](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10).
- [Adams–van Leeuwen–Trapa–Vogan, Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L51 "ClassicalFPP.ABPTV.External.split_integrals") · [Statement](../../../lean/ClassicalFPP/SplitKnappSteinValues.lean#L171) · [Printed type](../../../lean/verification/axiom-statements.txt#L25) · [Justification](Justification.md#associated-parabolics)

**(b) Statement.** For every quaternionic symplectic flag family with given compact degrees and real parameter family, there are such operators. The rank-one maps preserve the kernels of restriction to the active subgroup. The positive standard image assertion holds on the selected irreducible tempered summand.

**References.**

- [Knapp–Stein, *Intertwining operators for semisimple groups, II*, Theorem 6.6, Proposition 7.5 and (7.10), Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27).
- [Arthur, *Intertwining operators and residues I*, Theorem 2.1, (R2)–(R4), (R6)–(R7), pp. 28–29](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10).
- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).
- [Adams–van Leeuwen–Trapa–Vogan, Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L68 "ClassicalFPP.ABPTV.External.quaternionic_integrals") · [Statement](../../../lean/ClassicalFPP/SectionFiveQuaternionicKnappSteinInput.lean#L157) · [Printed type](../../../lean/verification/axiom-statements.txt#L30) · [Justification](Justification.md#associated-parabolics)

**(c) Statement.** For each [discrete orthogonal coefficient](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L42) of §6 with a remaining line there is a common tensor basis and a compatible family of normalized values. Its elementary restrictions act in the active Levi. For opposite parabolics the zero-parameter comparison and the positive integral agree in stages on each simple tempered summand. See the [precise compact evaluation conditions](../../../lean/AlgebraicFPP/IntegralTemperedFaces.lean).

**References.**

- [Knapp–Stein, *Intertwining operators for semisimple groups, II*, Theorem 6.6, Proposition 7.5 and (7.10), Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27).
- [Arthur, *Intertwining operators and residues I*, Theorem 2.1, (R2)–(R4), (R6)–(R7), pp. 28–29](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10).
- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).
- [Adams–van Leeuwen–Trapa–Vogan, Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L35 "ClassicalFPP.SectionSix.External.normalized_integrals") · [Statement](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L80) · [Printed type](../../../lean/verification/axiom-statements.txt#L9) · [Justification](Justification.md#associated-parabolics)

### 9. Relative lowest degrees

**Statement.** In the strictly opposed relative split inductions of §4, identify both coefficient spaces with the same tensor product of discrete planes, real lines and a scalar holomorphic factor of lowest weight $`(A,\ldots,A)`$ for $`A>m`$, where $`m`$ is the residual symplectic rank. For every nonzero intertwiner $`T`$ there is one scalar $`c\ne0`$ such that
$$
  j_2\operatorname{ev}_2(Tv)=c\,j_1\operatorname{ev}_1(v)
$$
for all vectors $`v`$ in the specified least active degrees. The maps $`j_i`$ identify the two inducing spaces with the fixed coefficient space. The inactive factors are unrestricted.

**References.**

- [Knapp–Stein, *Intertwining operators for semisimple groups, II*, Theorem 6.6, Proposition 7.5 and (7.10), Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27).
- [Adams–van Leeuwen–Trapa–Vogan, Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).
- [Adams–van Leeuwen–Trapa–Vogan, the odd circle calculation, pp. 62–63](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=62).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L47 "ClassicalFPP.ABPTV.External.relative_scalar") · [Statement](../../../lean/ClassicalFPP/SplitLowestScalar.lean#L87) · [Printed type](../../../lean/verification/axiom-statements.txt#L24) · [Justification](Justification.md#the-relative-scalar)

### 10. The positive standard image

**Statement.** Let the zero-exponent induction in the coarse Levi contain a simple tempered summand $`T`$ with a retraction. Suppose that the inducing exponent is strictly positive on the coarse radical. Every nonzero standard comparison from the induction of $`T`$ to its opposite has simple image equal up to isomorphism to the prescribed quotient, with the required lowest compact types. This assertion is made for each such summand separately.

**References.**

- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).
- [Adams–van Leeuwen–Trapa–Vogan, Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L55 "ClassicalFPP.ABPTV.External.split_image") · [Statement](../../../lean/ClassicalFPP/SplitPositiveImage.lean#L69) · [Printed type](../../../lean/verification/axiom-statements.txt#L26) · [Justification](Justification.md#the-positive-image)

### 11. Unitary induction on a face

**Statement.** For the discrete orthogonal data in 8(c), group equal real exponents, including the zero block, and remove the common twists. The induction at zero in the resulting Levi is a unitarizable Harish–Chandra module. The [finite commuting algebra and the splitting of inclusions](../../../lean/AlgebraicFPP/IntegralUnitaryCommutant.lean) are deductions.

**References.**

- [Knapp–Stein II, §§1 and 13, in particular Theorem 13.4](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L29 "ClassicalFPP.SectionSix.External.unitary_induction") · [Statement](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L76) · [Printed type](../../../lean/verification/axiom-statements.txt#L3) · [Justification](Justification.md#unitary-induction-on-a-face)

## V. The general linear groups

### 12. The full Levi correspondence

For a Hermitian module $`X`$ and a compact type $`\sigma`$ with fixed invariant positive norm, let $`q_\sigma(X)`$ be the negative index on $`\operatorname{Hom}_K(\sigma,X)`$ of the Hermitian form obtained by taking the trace over $`\sigma`$. Let $`Y`$ be the almost spherical **full Levi** correspondent of $`X`$ in Vogan’s Theorem 6.19. A small type here is one of the types of Definition 7.6 with a change in a single factor and the lowest characters in all other factors. Write $`\omega`$ for that Levi type and $`\sigma`$ for the corresponding ambient type of Definition 9.3 and Corollary 9.4. Both forms are normalized to be positive on the respective lowest types. The comparison assumed in the following two assertions is
$$
 q_\omega(Y)\leq q_\sigma(X).
$$
The [comparison with a single factor](../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L71) is proved from this inequality. In both assertions the ordinary exponents, the shifted inducing infinitesimal character and the factors of $`Y`$ are required for the **same** lowest-type correspondent.

**(a) Statement.** In the real special linear coordinates of §9.3, extend the compact pair by one reflection and adjoin the positive scalar direction with trivial character. Use the orthogonal labels, the determinant action, uniqueness of the real standard parameters and the full ordinary inducing representation on a flag of planes when the line parameters pair. The compact representation on a plane of degree one is the sum of the two limit strings. For every simple full-group module in this construction **admitting a nondegenerate invariant Hermitian form**, take the standard quotient and the full Levi correspondent with the parameters of (25), the compact labels of §§7–9 of Vogan, and the preceding comparison. The full flag statement precedes [restriction to the positive component](../../../lean/AlgebraicFPP/RealPlaneInduction.lean). The latter is proved in Lean.

**References.**

- [Vogan, *The unitary dual of GL(n) over an archimedean field*, §§5–6, (5.18)–(5.31) and Theorem 6.19](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=11).
- [Vogan, Lemma 7.4, Definition 7.6, Lemmas 8.8 and 9.1, Definition 9.3, Corollary 9.4 and Proposition 10.2(a)–(b), pp. 470–475](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=27).
- [Okada, *Pieri rules for classical groups*, Theorem 3.2(2), Corollaries 3.3 and 3.4 and Remark 3.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i4p43/pdf#page=10).
- [Adams–van Leeuwen–Trapa–Vogan, *Unitary representations of real reductive groups*, Theorem 6.1, (6.4) and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L21 "ClassicalFPP.SectionNine.External.real_correspondence") · [Statement](../../../lean/AlgebraicFPP/VoganOrthogonalSpectrum.lean#L32) · [Printed type](../../../lean/verification/axiom-statements.txt#L16) · [Justification](Justification.md#the-full-real-group)

**(b) Statement.** In the quaternionic special linear coordinates of §9.2, extend the simple Hermitian module trivially across the positive scalars. For its prescribed lowest weight the shifted inducing character and the full Levi correspondent have the common quaternionic parameters of (25). For each nonempty fiber of the degree function take the associated factor, with its spherical representation after removal of the angular character. For fibers of size at least two use the preceding full-Levi comparison.

**References.**

- [Vogan, *The unitary dual of GL(n) over an archimedean field*, §§5–6, (5.18)–(5.31) and Theorem 6.19](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=11).
- [Vogan, Lemma 7.4, Definition 7.6, Lemmas 8.8 and 9.1, Definition 9.3, Corollary 9.4 and Proposition 10.2(a)–(b), pp. 470–475](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=27).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L26 "ClassicalFPP.SectionNine.External.quaternionic_correspondence") · [Statement](../../../lean/AlgebraicFPP/VoganQuaternionicSpectrum.lean#L27) · [Printed type](../../../lean/verification/axiom-statements.txt#L17) · [Justification](Justification.md#the-quaternionic-group)

**(c) Statement.** For $`\mathrm{GL}(2,\mathbb R)`$ divide out the positive scalar subgroup and use the [full orthogonal coordinates](../../../lean/AlgebraicFPP/RealTwoCoordinates.lean#L58). For an admissible partition $`\mu=(\mu_1,\mu_2)`$ put $`k=\mu_1-\mu_2`$. The two degree-zero extensions are the trivial and determinant characters. For $`k>0`$ the restriction to the circle has weights $`k,-k`$. Use these [compact labels](../../../lean/AlgebraicFPP/RealTwoCoordinates.lean#L81) with the orthogonal two-box rule. Let $`X`$ be simple with nondegenerate invariant Hermitian form, real infinitesimal character and a lowest type of degree $`k`$.

- If $`k<2`$, the [two real character parameters](../../../lean/AlgebraicFPP/RealTwoData.lean#L41) give the infinitesimal character in (25) and the full Levi data of 12(a), including the comparison for a small type in a parity factor of size two.
- If $`k\ge 2`$, the [inducing module](../../../lean/AlgebraicFPP/RealTwoInduction.lean#L55) for the compact Cartan is one-dimensional. Its unshifted parameter on the positive coroot is $`k-2`$. The degree-zero induced module is simple and contains $`X`$ as a subquotient.

**References.**

- [Vogan, Proposition 5.17 and (5.18)–(5.23), pp. 461–462](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=13), and [Lemma 6.9, Definition 6.11 and (6.12), pp. 465–466](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=17).
- [Vogan, Definition 3.7, p. 454](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=6), [Theorems 6.18(b) and 6.19(a)–(b), pp. 468–469](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20), and [Corollary 9.4 and Proposition 10.2(a)–(b), pp. 474–475](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=26).
- [Okada, Theorem 3.2(2) and Corollary 3.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i4p43/pdf#page=10).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/RealTwoProposition.lean#L50 "ClassicalFPP.ABPTV.External.real_two_correspondence") · [Statement](../../../lean/AlgebraicFPP/RealTwoData.lean#L54) · [Printed type](../../../lean/verification/axiom-statements.txt#L32) · [Justification](Justification.md#the-real-group-in-dimension-two)

## The three hypotheses of Section 7

In the [printed statements of Theorem 1.1 and Corollary 10.2](../../../lean/verification/theorem-statements.txt#L358) the following are explicit arguments. They are excluded from the count of eighteen axioms.

| Hypothesis | Content |
| --- | --- |
| [PlaneInductionTheorems](../../../lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L41) | Hermitian criterion, ordinary parameters, full linear series and associated operators for the genuine plane data. |
| [SplitOrdinaryCorrespondence](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L29) | Occurrence of the prescribed split constituent in the fine ordinary induction at the oriented parameter. |
| [FinePrincipalIntegrals](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L66) | Normalized comparison, unitary commuting algebra, Langlands image and equivalence assertions for the genuine fine coefficient. |

The [descent theorem](../../../lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L32) takes these three arguments and uses the integral projection of §6. The two [special linear theorems](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean) use none of them.
