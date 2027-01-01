# Assumptions and references

The twelve entries below give nineteen external results. [Theorem 1.1 and Corollary 10.2](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L77-L98) use eighteen of them and assume [three further statements on genuine representations](#the-three-hypotheses-of-section-7). Entry 12(c) is used only in the separate proof of Proposition 9.2 in real dimension two. Each assumption links to its Lean declaration and [printed type](../../../lean/verification/axiom-statements.txt).

| Result | External assumptions | Additional hypotheses from §7 |
| --- | ---: | ---: |
| [Integral projection, §§6.2–6.3](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) | 4 | 0 |
| [Theorem 1.1 for the quaternionic special linear case, §9.2](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L100) | 3 | 0 |
| [Proposition 9.2 for the full real group in dimension two](../../../lean/AlgebraicFPP/RealTwoProposition.lean#L55) | 2 | 0 |
| [Theorem 1.1 for the real special linear case, §9.3](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L47) | 3 | 0 |
| [Theorem 1.1, classical reduction](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L77) | 18 | 3 |
| [Corollary 10.2, product deduction](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L88) | 18 | 3 |

The [dependency table](dependence.md#which-assumptions-are-used) excludes the three logical axioms of Lean. The last two statements are conditional on the [three genuine hypotheses](#the-three-hypotheses-of-section-7). The [proof of Theorem 2.3](../../../lean/verification/README.md) is independent of all nineteen assumptions. The [index by manuscript application](cited-results.md) also records citations used in intermediate arguments.

**Notation.** Let $`K`$ be a maximal compact subgroup of $`G`$ and
$`\mathfrak g=\mathfrak k\oplus\mathfrak p`$ the complexified Cartan decomposition.
All modules are Harish–Chandra modules unless otherwise indicated.
Let $`\tau`$ be an irreducible $`K`$-type. Its multiplicity in $`X`$ is

```math
 [X:\tau]_K=\dim_{\mathbb C}\mathrm{Hom}_K(\tau,X).
```

The $`\tau`$-isotypic component of $`X`$ is

```math
 X(\tau)=\sum_{f\in\mathrm{Hom}_K(\tau,X)} f(\tau).
```

Write $`\chi_\xi`$ for the infinitesimal character of parameter $`\xi`$ and $`\chi_X`$ for that of $`X`$ when it exists.
We use the [notation and parameter hypotheses](https://github.com/kdwong/FPP-Level-p/blob/a5a151a863214109a1f925040b056ae45491365d/docs/knowledge/paper/admissions.md) of the corresponding sections. All inductions are normalized. Write $`J\preceq I`$ or $`J\preccurlyeq I`$ if $`J`$ is an irreducible subquotient of $`I`$. For $`P=MAN`$ put

```math
I_P^G(Z,\nu)=\mathrm{Ind}_P^G(Z\otimes e^\nu).
```

For a compact highest weight $`\mu`$ let $`V_\mu`$ be its type and let $`\rho_c`$ be the half-sum of the positive compact roots.
Put

```math
\begin{aligned}
 \mathcal L(X)&=\left\{V_\mu:X(V_\mu)\ne0,\,
 \|\mu+2\rho_c\|^2=\min_{X(V_\eta)\ne0}\|\eta+2\rho_c\|^2\right\},\\
 X_{\le\mathfrak p}
 &=\sum_{\delta\in\mathcal L(X)}
 \left(X(\delta)+\sum_{\tau\subseteq\delta\otimes\mathfrak p}X(\tau)\right).
\end{aligned}
```

The norm is induced by the Killing form on the semisimple part. A scalar degree is held fixed in entry 4.
For an invariant Hermitian form $`B`$, write

```math
 \mathrm{Indef}(B,W)\quad\Longleftrightarrow\quad
 \exists v,w\in W,\qquad B(v,v)>0>B(w,w).
```

For a positive system with simple roots $`\Pi`$, the fundamental parallelepiped in the dominant real chamber is

```math
 \mathcal P=\{\Lambda:0\le\langle\Lambda,\alpha^\vee\rangle\le1
                   \text{ for every }\alpha\in\Pi\}.
```

For a $`\theta`$-stable parabolic $`\mathfrak q=\mathfrak l+\mathfrak u`$ put
$`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$ and $`\rho(\mathfrak u)=\tfrac12\sum_{\alpha\in\Delta(\mathfrak u)}\alpha`$.
Write $`\mathcal L_S^{\mathfrak q}`$ and $`\mathcal R^S_{\mathfrak q}`$ for normalized left and right cohomological induction.
We say that $`X`$ has a [proper weakly good realization](../../../lean/AlgebraicFPP/WeaklyGood.lean#L33)
if there exist $`\mathfrak q\subsetneq\mathfrak g`$ and an irreducible Levi module $`Z`$ of infinitesimal character $`\xi`$ with

```math
 X\simeq\mathcal R^S_{\mathfrak q}(Z),\qquad
 \mathrm{Re}\,\langle\xi+\rho(\mathfrak u),\alpha^\vee\rangle\ge0
 \quad(\alpha\in\Delta(\mathfrak u)).
```

The [left-induction formulation](../../../lean/AlgebraicFPP/LeftMain.lean#L40) gives the same condition.

## I. Real forms and cohomological induction

### 1. Classical real forms

**Statement.** Let $`\mathfrak g_0`$ be noncompact and simple, with simple complexification of type $`A,B,C`$ or $`D`$. Up to isomorphism,

```math
\mathfrak g_0\in
\left\{
\begin{array}{l}
\mathfrak{sl}(n,\mathbb R),\quad\mathfrak{su}^*(2n),\quad\mathfrak{su}(p,q),\\
\mathfrak{so}(p,q),\quad\mathfrak{so}^*(2n),\\
\mathfrak{sp}(2n,\mathbb R),\quad\mathfrak{sp}(p,q)
\end{array}
\right\}.
```

**References.**

- A. W. Knapp, [*Representation Theory of Semisimple Groups*](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=12), Princeton University Press (1986, repr. 2001), I.1 and Appendix C, pp. 713–718.
- A. W. Knapp, [*Lie Groups Beyond an Introduction*](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=427), 2nd ed., Birkhäuser (2002), §§VI.9–10, Theorems 6.88 and 6.96 and the enumeration beginning on p. 413.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L35 "ClassicalFPP.ABPTV.External.real_forms") · [Statement](../../../lean/AlgebraicFPP/ClassicalMatrixRealForms.lean#L58) · [Printed type](../../../lean/verification/axiom-statements.txt#L19)

### 2. The good range

**Statement.** Let $`\mathfrak q=\mathfrak l+\mathfrak u`$ be a proper $`\theta`$-stable parabolic. Assume that $`K_{\mathbb C}`$ is connected, its adjoint action is defined over $`\mathbb R`$ and the compact Levi is linearly reductive. For every simple Levi module $`Z`$ of infinitesimal character $`\xi`$ and $`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$,

```math
\mathrm{Re}\,\langle\xi+\rho(\mathfrak u),\alpha^\vee\rangle>0
\quad(\alpha\in\Delta(\mathfrak u))
\quad\Longrightarrow\quad
\mathcal L_S^{\mathfrak q}(Z)\ \text{is nonzero and irreducible}.
```

**References.**

- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=32), Princeton Mathematical Series **45** (1995), Theorem 0.50.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L13 "ClassicalFPP.ABPTV.External.good_range") · [Statement](../../../lean/AlgebraicFPP/ClassicalLeftInduction.lean#L20) · [Printed type](../../../lean/verification/axiom-statements.txt#L18)

## II. Complex and unitary groups

### 3. The complex classical case and its spherical specialization

**Statement.** (a) Let $`G`$ be a complex simple classical group regarded as a real group. Let $`(X,B)`$ be simple Hermitian with dominant real parameter $`\Lambda`$ and no proper weakly good realization. Then

```math
\max_{\alpha\in\Pi}\langle\Lambda,\alpha^\vee\rangle>1
\quad\Longrightarrow\quad
B|_{X_{\leq\mathfrak p}}\ \text{is indefinite}.
```

(b) Let $`J`$ be simple spherical Hermitian for $`\mathrm{GL}(s,\mathbb C)`$. Let $`\xi`$ be the real parameter of the first of the [two complex summands](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean#L33). Normalize $`B`$ and order $`\nu`$ by

```math
B|_{J^{U(s)}}>0,\qquad \nu=2\xi,\qquad
\nu_1\ge\cdots\ge\nu_s,\qquad \nu_{s+1-i}=-\nu_i .
```

For the conjugation action of $`U(s)`$ on $`\mathfrak{sl}_s(\mathbb C)`$ and every $`1\le i < s`$,

```math
\nu_i-\nu_{i+1}>2
\quad\Longrightarrow\quad
\exists\,v\in J(\mathfrak{sl}_s(\mathbb C)),\qquad B(v,v)<0 .
```

**References.**

- C.-P. Dong and K. D. Wong, [*Vogan’s FPP conjecture for complex Lie groups*](https://doi.org/10.1090/tran/9626), Trans. Amer. Math. Soc. **379** (2026), 867–884, Conjecture 2.7 and [its proof in §4](https://arxiv.org/pdf/2407.16512#page=11).
- For (b) see the [spherical case, p. 11 of the preprint](https://arxiv.org/pdf/2407.16512#page=11), which invokes D. Barbasch and D. Ciubotaru, *Spherical unitary principal series*, Pure Appl. Math. Q. **1** (2005), 755–789, Lemma 3.3, and *Whittaker unitary dual for affine graded Hecke algebras of type E*, Compos. Math. **145** (2009), 1563–1616, Lemma 3.2.

**Lean.** [Assumption (a) – Complex simple groups](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L38 "ClassicalFPP.ABPTV.External.complex_classical") · [Statement](../../../lean/AlgebraicFPP/ClassicalCases.lean#L27) · [Printed type](../../../lean/verification/axiom-statements.txt#L20)

[Assumption (b) – Spherical adjoint type](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L15 "ClassicalFPP.SectionNine.External.complex_spherical") · [Statement](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean#L51) · [Printed type](../../../lean/verification/axiom-statements.txt#L15)

### 4. Unitary groups

**Statement.** Let $`G=U(p,q)`$, $`K=U(p)\times U(q)`$ and $`n=p+q>0`$. Fix a simple Hermitian $`(X,B)`$ with dominant real parameter $`\Lambda`$ on the traceless part. Fix the [scalar character](../../../lean/AlgebraicFPP/ScalarCircleFirstLevelRestriction.lean#L48) by

```math
\pi_X(zI_n)=z^a\,1_X\qquad (|z|=1,\quad a\in\mathbb Z,\quad 0\le a < n).
```

If $`X`$ has no [proper weakly good realization](../../../lean/AlgebraicFPP/ScalarCircleProper.lean#L28) of this scalar degree, then

```math
\max_{\alpha\in\Pi}\langle\Lambda,\alpha^\vee\rangle>1
\quad\Longrightarrow\quad
B|_{X_{\leq\mathfrak p}}\ \text{is indefinite}.
```

**References.**

- K. D. Wong, *On some conjectures of the unitary dual of* $`U(p,q)`$, [Adv. Math. **442** (2024), 109584](https://doi.org/10.1016/j.aim.2024.109584), §§6–7, Lemma 7.2 and the proof of Conjecture 2.15, pp. 36–37.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L42 "ClassicalFPP.ABPTV.External.unitary_degrees") · [Statement](../../../lean/AlgebraicFPP/UnitaryDegrees.lean#L28) · [Printed type](../../../lean/verification/axiom-statements.txt#L23)

## III. Hermitian forms and ordinary parameters

### 5. The Cartan involution

**Statement.** For the [orthogonal pair of §6](../../../lean/AlgebraicFPP/IntegralInvolutiveCriterion.lean#L20), let $`X`$ be simple of real infinitesimal character, with action $`\pi`$ and Cartan involution $`\theta`$. Then

```math
X\ \text{is Hermitian}
\quad\Longleftrightarrow\quad
\exists\,T\in\mathrm{End}_K(X),\qquad
T^2=1_X,\qquad
T\,d\pi(D)=d\pi(\theta D)T\quad(D\in\mathfrak g).
```

**References.**

- D. Davis and L. Mason-Brown, [*The FPP conjecture for real reductive groups*](https://arxiv.org/pdf/2411.01372#page=7), arXiv:2411.01372, Lemma 2.4.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L21 "ClassicalFPP.SectionSix.External.hermitian_involution") · [Statement](../../../lean/AlgebraicFPP/IntegralInvolutiveCriterion.lean#L20) · [Printed type](../../../lean/verification/axiom-statements.txt#L1)

### 6. Split symplectic groups

**Statement.** Let $`G=\mathrm{Sp}(2n,\mathbb R)`$ and let $`X`$ be simple with real infinitesimal character. Fix a lowest $`U(n)`$-type of highest weight $`\mu`$. Let $`L`$ be the Levi subgroup attached to $`\mu`$ and $`Z`$ the corresponding module for $`L`$. In the [fine classification of §4](../../../lean/ClassicalFPP/ExternalSymplecticClassification.lean#L31), choose an ordinary parabolic $`P`$, a [fine representation](../../../lean/ClassicalFPP/OrdinaryFineCharacters.lean#L23) $`\gamma`$ and a [dominant real exponent](../../../lean/ClassicalFPP/ExternalDiscreteSeriesInduction.lean#L150) $`\nu`$ realizing $`Z`$. For each such realization the corresponding discrete coefficient $`\Delta_\gamma`$ gives

```math
I_{P\cap L}^L(\gamma,\nu)\twoheadrightarrow Z
\quad\Longrightarrow\quad
I_P^G(\Delta_\gamma,\nu)\twoheadrightarrow X .
```

Explicitly, for the [fine parameters](../../../lean/ClassicalFPP/ExternalSymplecticParameters.lean#L114) of [equations (9)–(10)](../../../paper/FPP_Classical.pdf#page=26), put

```math
n=m+2R+j+b,\qquad A=m+1,\qquad 2\le k_1\le\cdots\le k_R\quad(R>0),
```

```math
\mu=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R).
```

Write $`D_k`$ for the discrete series of $`\mathrm{GL}(2,\mathbb R)`$ with lowest circle weights $`\pm k`$, $`k\ge2`$, and trivial positive scalar character. Let $`H_m`$ be the scalar holomorphic discrete series of $`\mathrm{Sp}(2m,\mathbb R)`$ of lowest type $`\det^A`$, with $`H_0=\mathbf1`$. Let $`t_i`$ be the exponents of the planes and $`y_\alpha,x_\iota`$ those of the original sign and trivial lines, respectively. For $`\nu=(t,y,x)`$ the inducing representation is

```math
\begin{aligned}
\Delta_\gamma\otimes e^\nu
&=\Bigl(\mathop{\boxtimes}_{i=1}^{R}D_{k_i}|\det|^{t_i}\Bigr)
  \boxtimes\Bigl(\mathop{\boxtimes}_{\alpha=1}^{j}\mathrm{sgn}^{A}|\cdot|^{y_\alpha}\Bigr)\\
&\qquad\boxtimes\Bigl(\mathop{\boxtimes}_{\iota=1}^{b}\mathrm{sgn}^{A-1}|\cdot|^{x_\iota}\Bigr)
  \boxtimes H_m .
\end{aligned}
```

For every flag order $`g`$ refining the weak order of $`(t,y,x)`$,

```math
\mathrm{Ind}_{P_g}^{G}\bigl(\Delta_\gamma\otimes e^\nu\bigr)\twoheadrightarrow X .
```

For the central block of rank $`n_0`$ in [Lemma 4.4](../../../paper/FPP_Classical.pdf#page=23), after duality if necessary, take $`m=0`$, $`R=s`$ and $`k_i=2`$ for every $`i`$. Thus $`A=1`$ and, up to permutation of the lines,

```math
n_0=2s+j+b,\qquad \mu^0=(1^{s+j},0^b,(-1)^s),
```

```math
\Delta_\gamma\simeq D_2^{\boxtimes s}\boxtimes
\mathrm{sgn}^{\boxtimes j}\boxtimes\mathbf1^{\boxtimes b}.
```

**References.**

- S. Salamanca-Riba and D. A. Vogan, Jr., [*On the classification of unitary representations of reductive Lie groups*](https://arxiv.org/pdf/math/9811189#page=22), Ann. of Math. **148** (1998), 1067–1133, Propositions 4.1(c), 4.2 and Theorem 4.3, pp. 1088–1090.
- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).
- A. W. Knapp, [*Representation Theory of Semisimple Groups*](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=12), Princeton University Press (1986, repr. 2001), Chapters VI, XII and XV.

**Lean.** [Fine and discrete data](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L59 "ClassicalFPP.ABPTV.External.symplectic_classification") · [Statement](../../../lean/ClassicalFPP/ExternalSymplecticClassification.lean#L31) · [Printed type](../../../lean/verification/axiom-statements.txt#L27)

[Split symplectic quotient](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L63 "ClassicalFPP.ABPTV.External.split_correspondence") · [Statement](../../../lean/ClassicalFPP/ExternalSymplecticParameters.lean#L196) · [Printed type](../../../lean/verification/axiom-statements.txt#L28)

### 7. Orthogonal and quaternionic symplectic groups

**Statement.**

**(a) Integral orthogonal quotient.** Let $`Y`$ be simple for the integral factor $`G'`$ of [§6](06.md), of signature $`(c+d,c)`$ up to interchange, with trivial common full rotation. Use the [projected pair](../../../lean/AlgebraicFPP/IntegralProjectedPair.lean#L38) and [common indexing](../../../lean/ClassicalFPP/SectionSixRetainedCoordinates.lean#L82) of [Lemma 6.3](../../../paper/FPP_Classical.pdf#page=40). Let $`r`$, $`f`$ and $`j`$ count the planes, real lines and sign characters, respectively. The lowest compact type is $`\mathbf1\boxtimes V_\lambda`$, where

```math
c=2r+f,\qquad f>0,\qquad 0\le 2j\le f,
```

```math
\lambda=(\ell_1,\ldots,\ell_r,1^j,0^{\lfloor c/2\rfloor-r-j}),
```

```math
2\le \ell_a\le d+1,\qquad h_a=\frac{\ell_a-1}{2},\qquad y_a\ge0\quad(1\le a\le r),
```

```math
\ell_a\ge\ell_{a'}\quad(1\le a < a'\le r),\qquad x_i\ge0\quad(1\le i\le f).
```

One can choose an orthogonal frame and a set $`S\subseteq\{1,\ldots,f\}`$ with $`|S|=j`$ such that for **every** flag order $`g`$ refining the weak order of $`(y,x)`$,

```math
\mathrm{Ind}_{P_g}^{G'}
\left(
\Bigl(\mathop{\boxtimes}_{a=1}^rD_{\ell_a}|\det|^{y_a}\Bigr)
\boxtimes
\Bigl(\mathop{\boxtimes}_{i=1}^f\mathrm{sgn}^{\mathbf1_S(i)}|\cdot|^{x_i}\Bigr)
\boxtimes\mathbf1_{\mathrm{SO}(d)}
\right)\twoheadrightarrow Y .
```

**(b) Quaternionic symplectic subquotient.** Let $`J`$ be simple for $`\mathrm{Sp}(s+m,s)`$ with the [lowest-type data](../../../lean/ClassicalFPP/ExternalQuaternionicParameters.lean#L44) of [§5](05.md). Write $`P`$ for the flag parabolic with Levi $`(\mathbb H^\times)^s\times\mathrm{Sp}(m)`$. For $`k\in\mathbb Z_{\ge0}`$ and $`x\in\mathbb R`$, use the two-dimensional complex realization of $`\mathbb H^\times`$ and put

```math
\sigma_{k,x}(q)=(q\bar q)^{x-k/2}\,\mathrm{Sym}^k(q)
\qquad(q\in\mathbb H^\times).
```

For some signed permutation $`a=(\pi,\varepsilon)`$ of the inducing data, with $`k_i^a=k_{\pi^{-1}(i)}`$ and $`x_i^a=\varepsilon_i x_{\pi^{-1}(i)}`$,

```math
J\preceq\mathrm{Ind}_P^{\mathrm{Sp}(s+m,s)}
\left(\Bigl(\mathop{\boxtimes}_{i=1}^{s}\sigma_{k_i^a,x_i^a}\Bigr)
\boxtimes\mathbf1_{\mathrm{Sp}(m)}\right).
```

**References.**

- (a) S. Salamanca-Riba and D. A. Vogan, Jr., [*On the classification of unitary representations of reductive Lie groups*](https://arxiv.org/pdf/math/9811189#page=22), Ann. of Math. **148** (1998), 1067–1133, Propositions 4.1(c), 4.2 and Theorem 4.3, pp. 1088–1090.
- (a) J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).
- (b) J.-S. Li, A. Paul, E.-C. Tan and C.-B. Zhu, *The explicit duality correspondence of* $`(\mathrm{Sp}(p,q),\mathrm O^*(2n))`$, [J. Funct. Anal. **200** (2003), 71–100](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=6), §2.2, (2.9), Definition 2.10 and (2.11), pp. 76–77. See also [(5.7), pp. 90–91](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=20).

**Lean.** [Assumption (a) – Integral orthogonal quotient](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L25 "ClassicalFPP.SectionSix.External.ordinary_quotient") · [Statement](../../../lean/AlgebraicFPP/IntegralParameterCorrespondence.lean#L52) · [Printed type](../../../lean/verification/axiom-statements.txt#L2)

[Assumption (b) – Quaternionic symplectic subquotient](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L72 "ClassicalFPP.ABPTV.External.symplectic_correspondence") · [Statement](../../../lean/ClassicalFPP/ExternalQuaternionicParameters.lean#L73) · [Printed type](../../../lean/verification/axiom-statements.txt#L31)

## IV. Associated parabolics and tempered summands

### 8. Normalized standard intertwining operators

**Statement.** Let $`P,Q,R`$ be associated parabolics with common Levi $`M`$ and coefficient $`Z`$. For (a) [split symplectic flags](../../../lean/ClassicalFPP/SplitKnappSteinValues.lean#L171) (§4), (b) quaternionic symplectic flags (§5) and (c) integral orthogonal flags (§6), use the compatibly normalized operators

```math
A_{Q\mid P}(\nu):I_P^G(Z,\nu)\longrightarrow I_Q^G(Z,\nu).
```

**Regularity on the closed chamber.**

```math
\mathrm{Re}\,\nu(\alpha^\vee)\ge0
\quad(\mathfrak g_\alpha\subseteq\mathfrak n_P\cap\overline{\mathfrak n}_Q)
\quad\Longrightarrow\quad A_{Q\mid P}\text{ is regular at }\nu .
```

In the identities below, take a common regular value of $`\nu`$.

**Composition.**

```math
A_{P\mid P}=1,\qquad A_{R\mid Q}A_{Q\mid P}=A_{R\mid P}.
```

**Rank-one reduction.** Along any shortest chain of adjacent parabolics $`P=P_0,\ldots,P_r=Q`$,

```math
\boxed{A_{Q\mid P}=A_{P_r\mid P_{r-1}}\cdots A_{P_1\mid P_0}} .
```

For adjacent $`P,Q`$, let $`R_P,R_Q`$ denote restriction to the rank-one Levi and $`B_u`$ its intertwiner at the restricted parameter $`u`$. Then

```math
R_Q A_{Q\mid P}=B_u R_P .
```

**Induction in stages.** Identify the inner inductions at zero by $`u_0:U_0\xrightarrow{\sim}U'_0`$. For the outer induction functors $`F,F'`$ and their standard operators $`B_V:F(V)\to F'(V)`$,

```math
U_0=\bigoplus_j T_j
\quad\Longrightarrow\quad
\boxed{B_{U_0}=\bigoplus_j B_{T_j}} .
```

Under the stage isomorphisms $`I_P^G(Z,\nu)\simeq F(U_0)`$ and $`I_{\bar P}^G(Z,\nu)\simeq F'(U'_0)`$, [each irreducible summand](../../../lean/AlgebraicFPP/IntegralInnerOpposition.lean#L58) $`i:T\hookrightarrow U_0`$ satisfies

```math
B_{U_0}F(i)=F'(i)B_T,\qquad
A_{\bar P\mid P}F(i)=F'(u_0 i)B_T .
```

**References.**

- A. W. Knapp and E. M. Stein, [*Intertwining operators for semisimple groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27), Invent. Math. **60** (1980), 9–84, Theorem 6.6, [Proposition 7.5 and (7.10)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=36), [Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=43).
- J. Arthur, [*Intertwining operators and residues I. Weighted characters*](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10), J. Funct. Anal. **84** (1989), 19–84, Theorem 2.1, (R2)–(R4), (R6)–(R7), pp. 28–29.
- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83). For (b) and (c) see also [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).

**Lean.** [Assumption (a) – Split symplectic group](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L51 "ClassicalFPP.ABPTV.External.split_integrals") · [Statement](../../../lean/ClassicalFPP/SplitKnappSteinValues.lean#L171) · [Printed type](../../../lean/verification/axiom-statements.txt#L25)

[Assumption (b) – Quaternionic symplectic group](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L68 "ClassicalFPP.ABPTV.External.quaternionic_integrals") · [Statement](../../../lean/ClassicalFPP/SectionFiveQuaternionicKnappSteinInput.lean#L157) · [Printed type](../../../lean/verification/axiom-statements.txt#L30)

[Assumption (c) – Integral orthogonal parameters](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L35 "ClassicalFPP.SectionSix.External.normalized_integrals") · [Statement](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L80) · [Printed type](../../../lean/verification/axiom-statements.txt#L9)

### 9. Relative lowest degrees

**Statement.** For the opposite rank-one parabolics $`P_1,P_2`$ in $`L_y`$ of [§4](04.md), let $`\nu`$ be real and strictly positive on the radical of $`P_1`$. Put

```math
I_i=I_{P_i}^{L_y}(Z_i,\nu),\qquad
j_i:Z_i\xrightarrow{\sim}Z,\qquad
0\ne T\in\mathrm{Hom}_{L_y}(I_1,I_2).
```

One normalization fixes all [lowest types](../../../lean/ClassicalFPP/SplitRankOneCompactTypes.lean#L87) below. Write $`W`$ for their sum, with the other factors unrestricted. Before Weyl translation, in the common compact picture,

```math
\boxed{\exists\,c_T\in\mathbb C^\times,\qquad
T|_W=c_T\,\mathrm{id}_W,\qquad
(c_T^{-1}T)|_W=\mathrm{id}_W .}
```

Equivalently,

```math
j_2((Tf)(1))=c_T\,j_1(f(1))\qquad(f\in W).
```

For line parities $`b_p,b_q`$, a plane $`D_k`$ or a [symplectic end](../../../lean/ClassicalFPP/SplitActiveDegrees.lean#L61) of rank $`m`$, the lowest types are

```math
\begin{aligned}
\text{Two lines}\quad & \mathrm{SO}(2)\text{ degrees }
\begin{cases}
0 & b_p+b_q\equiv0\pmod2,\\
\pm1 & b_p+b_q\equiv1\pmod2.
\end{cases}\\
\text{Line and plane}\quad & V_k\in\widehat{\mathrm{SO}(3)},\quad \dim V_k=2k+1.\\
\text{Symplectic end}\quad & \det^{m+1}\otimes(\mathbb C^{m+1})^*,\quad b_p\equiv m\pmod2.
\end{aligned}
```

The degrees $`+1`$ and $`-1`$ have the same scalar $`c_T`$.

**References.**

- A. W. Knapp and E. M. Stein, [*Intertwining operators for semisimple groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27), Invent. Math. **60** (1980), 9–84, Theorem 6.6, [Proposition 7.5 and (7.10)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=36), [Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=43).
- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83) and the [odd circle calculation, pp. 62–63](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=62).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L47 "ClassicalFPP.ABPTV.External.relative_scalar") · [Statement](../../../lean/ClassicalFPP/SplitLowestScalar.lean#L87) · [Printed type](../../../lean/verification/axiom-statements.txt#L24)

### 10. The positive standard image

**Statement.** For the outer parabolic $`P=LN`$ of [entry 8(a)](#8-normalized-standard-intertwining-operators), take an irreducible tempered summand $`T`$ of the inner induction at zero and a real exponent $`\nu`$ strictly positive on $`N`$. Put

```math
X=I_P^G(T,\nu),\qquad
0\ne B\in\mathrm{Hom}_G\bigl(X,I_{\bar P}^G(T,\nu)\bigr).
```

The image of $`B`$ is the [Langlands quotient](../../../lean/ClassicalFPP/SectionThreeAlgebraicTemperedSelection.lean#L326) $`J(T,\nu)`$, the unique irreducible quotient of $`X`$. For every irreducible quotient $`q:X\twoheadrightarrow Y`$,

```math
\ker q=\ker B,\qquad
\boxed{Y\simeq J(T,\nu)\simeq X/\ker B\simeq\mathrm{im}\,B}.
```

Every lowest $`K`$-type of $`X`$ survives.

```math
\mathcal L(X)\ne\varnothing,\qquad
\delta\in\mathcal L(X)\quad\Longrightarrow\quad
0<[J(T,\nu):\delta]_K<\infty .
```

**References.**

- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33), [Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L55 "ClassicalFPP.ABPTV.External.split_image") · [Statement](../../../lean/ClassicalFPP/SplitPositiveImage.lean#L69) · [Printed type](../../../lean/verification/axiom-statements.txt#L26)

### 11. Unitary induction on a face

**Statement.** Normalized induction of the unitary coefficient $`(Z,H)`$ at zero is a finite orthogonal sum of irreducible unitary representations.

Let $`L_y`$ be the Levi subgroup determined by equal exponents on a [face](../../../lean/AlgebraicFPP/PrincipalFixedRoots.lean#L18) of [§6](06.md). Then

```math
\boxed{U_y=I_{P\cap L_y}^{L_y}(Z,0)
\simeq \bigoplus_{i=1}^{r}U_i^{\oplus m_i}},
\qquad U_i\not\simeq U_j\ (i\ne j).
```

For Haar probability measure on $`K_y=K\cap L_y`$, the induced invariant form is

```math
B_y(f,g)=\int_{K_y} H(f(k),g(k))\,dk,\qquad
B_y(f,f)>0\quad(f\ne0).
```

Thus for [every submodule](../../../lean/AlgebraicFPP/IntegralUnitaryCommutant.lean#L24) $`V\subseteq U_y`$, with $`\mathfrak l_y=\mathrm{Lie}(L_y)_{\mathbb C}`$,

```math
U_y=V\oplus V^\perp,\qquad
\dim_{\mathbb C}\mathrm{End}_{(\mathfrak l_y,K_y)}(U_y)
=\sum_{i=1}^{r}m_i^2<\infty .
```

**References.**

- D. A. Vogan, Jr., [*The unitary dual of GL(n) over an archimedean field*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=28), Invent. Math. **83** (1986), 449–505, Proposition 10.5(b), p. 476.
- A. W. Knapp and E. M. Stein, [*Intertwining operators for semisimple groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=66), Invent. Math. **60** (1980), 9–84, §§1 and 13, in particular Theorem 13.4.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L29 "ClassicalFPP.SectionSix.External.unitary_induction") · [Statement](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L76) · [Printed type](../../../lean/verification/axiom-statements.txt#L3)

## V. The general linear groups

### 12. The full Levi correspondence

**Statement.** Negativity transfers from a spherical Levi factor to the first noncompact level.

In [§9](09.md#L21), let $`(V,B)`$ be irreducible Hermitian of real infinitesimal character with lowest $`K`$-type $`\delta`$ for

```math
\text{(a) }\mathrm{GL}(N,\mathbb R),\ N\ge3,\qquad
\text{(b) }\mathrm{GL}(n,\mathbb H),\qquad
\text{(c) }\mathrm{GL}(2,\mathbb R)/\mathbb R_{>0}.
```

Let $`(Y,H)`$ be the [full Levi correspondent](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20) at $`\delta`$, with lowest type $`\delta_L`$. For each degree $`k`$ of multiplicity $`n_k\ge2`$, remove the character twist to obtain the spherical factor $`(J_k,H_k)`$ with maximal compact subgroup $`K_k`$. Normalize by

```math
\bigl(\exists\,v\in V(\delta),\ B(v,v)>0\bigr),\qquad
H|_{Y(\delta_L)}>0,\qquad H_k|_{J_k^{K_k}}>0 .
```

For $`J_k`$ on $`\mathrm{GL}(n_k,\mathbb F)`$, let $`K_k`$ act by conjugation on the [type of Lemma 9.1](09.md#L11),

```math
\tau_k=\{D\in M_{n_k}(\mathbb F):D^*=D,\ \mathrm{tr}\,D=0\}
\otimes_{\mathbb R}\mathbb C,\qquad \mathbb F\in\{\mathbb R,\mathbb C,\mathbb H\}.
```

Restore the character and tensor $`\tau_k`$ with the other lowest lines to obtain $`\omega_k`$. Let $`\sigma_k`$ be the corresponding [real](../../../lean/AlgebraicFPP/VoganSelectedRow.lean#L30) or [quaternionic](../../../lean/AlgebraicFPP/VoganSelectedRow.lean#L74) type. Writing $`q_\tau`$ for the negative index on the multiplicity space of $`\tau`$, we have

```math
\sigma_k\subseteq\delta\otimes\mathfrak p,\qquad
\boxed{q_{\sigma_k}(V,B)\ge q_{\omega_k}(Y,H)\ge q_{\tau_k}(J_k,H_k)} .
```

The [first inequality](../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L43) is [Vogan’s Proposition 10.2(b) for the irreducible subquotient](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=27). The [second](../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L71) follows from positivity on the other lowest lines. Hence

```math
q_{\tau_k}(J_k,H_k)>0
\quad\Longrightarrow\quad q_{\sigma_k}(V,B)>0
\quad\Longrightarrow\quad B|_{V_{\le\mathfrak p}}\ \text{is indefinite}.
```

**References.**

- D. A. Vogan, Jr., [*The unitary dual of GL(n) over an archimedean field*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=11), Invent. Math. **83** (1986), 449–505. For (a) and (b) see §§5–6, (5.18)–(5.31), [Theorem 6.19](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20), [Lemma 7.4, Definition 7.6, Lemmas 8.8 and 9.1, Definition 9.3, Corollary 9.4 and Proposition 10.2(a)–(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=22), pp. 470–475.
- (c) Vogan, [Definition 3.7, p. 454](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=6), [Proposition 5.17 and (5.18)–(5.23), pp. 461–462](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=13), [Lemma 6.9, Definition 6.11 and (6.12), pp. 465–466](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=17), [Theorems 6.18(b) and 6.19(a)–(b), pp. 468–469](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20), [Corollary 9.4 and Proposition 10.2(a)–(b), pp. 474–475](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=26).
- (a), (c) S. Okada, [*Pieri rules for classical groups and equinumeration between generalized oscillating tableaux and semistandard tableaux*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i4p43/pdf#page=10), Electron. J. Combin. **23** (2016), Paper 4.43, Theorem 3.2(2) and Corollary 3.3. For (a) see also Corollary 3.4 and Remark 3.5.
- (a) J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).

**Lean.** [Assumption (a) – Real group](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L21 "ClassicalFPP.SectionNine.External.real_correspondence") · [Statement](../../../lean/AlgebraicFPP/VoganOrthogonalSpectrum.lean#L32) · [Printed type](../../../lean/verification/axiom-statements.txt#L16)

[Assumption (b) – Quaternionic group](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L26 "ClassicalFPP.SectionNine.External.quaternionic_correspondence") · [Statement](../../../lean/AlgebraicFPP/VoganQuaternionicSpectrum.lean#L27) · [Printed type](../../../lean/verification/axiom-statements.txt#L17)

[Assumption (c) – Real dimension two](../../../lean/AlgebraicFPP/RealTwoProposition.lean#L50 "ClassicalFPP.ABPTV.External.real_two_correspondence") · [Statement](../../../lean/AlgebraicFPP/RealTwoData.lean#L54) · [Printed type](../../../lean/verification/axiom-statements.txt#L32)

## The three hypotheses of Section 7

[Theorem 1.1 and Corollary 10.2](../../../lean/verification/theorem-statements.txt#L358) take three further hypotheses.
They are arguments of the [descent theorem](../../../lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L32), so the count of eighteen external axioms excludes them.

**Genuine planes.** [PlaneInductionTheorems](../../../lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L41)
is the conjunction of the [Hermitian criterion](../../../lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L24),
the [ordinary parameter correspondence](../../../lean/AlgebraicFPP/PlaneCartanCorrespondence.lean#L33),
the [full linear series](../../../lean/AlgebraicFPP/PlaneFullLinearSeries.lean#L57)
and the [associated intertwining integrals](../../../lean/AlgebraicFPP/PlaneAssociatedFacts.lean#L28)
for the mixed signature of §7.

**Split lines.** In the split case $`(c+d,c)`$ with $`c>0`$ and $`d=0,1`$, fix the frame of §7,
a lowest compact type $`\mu`$ of zero compact parameter and the oriented spectrum $`x\in\mathbb R_{\ge0}^c`$ of a simple module $`X`$.
For each positive flag $`y`$ with distinct entries and $`x_i < x_j\Rightarrow y_i < y_j`$, write $`P_y=M A N_y`$.
[SplitOrdinaryCorrespondence](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L29) requires an irreducible $`Z`$ with

```math
 dZ=0,\qquad \mathrm{Hom}_{K\cap M}(Z,\mu|_{K\cap M})\ne0,\qquad
 X\preccurlyeq I_{P_y}^G(Z,x).
```

**Fine lines.** For each [fine restriction](../../../lean/AlgebraicFPP/PrincipalFineType.lean#L33) $`Z`$ of dimension one,
[FinePrincipalIntegrals](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L66) requires the
[normalized comparisons for the flags and their restrictions on each face](../../../lean/AlgebraicFPP/PrincipalFactors.lean#L47).
These include the conditions on the zero induction $`U_0`$,

```math
 \dim_{\mathbb C}\mathrm{End}(U_0)<\infty,\qquad
 \forall i:V\hookrightarrow U_0,\quad\exists r:U_0\to V,\quad ri=1_V ,
```

and the image and equivalence assertions for the chosen simple summands.
