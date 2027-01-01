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

**Notation.** Let $`K`$ be a maximal compact subgroup of $`G`$ and
$`\mathfrak g=\mathfrak k\oplus\mathfrak p`$ the complexified Cartan decomposition.
All modules are Harish–Chandra modules unless otherwise indicated. Write
$$
 [X:\tau]_K=\dim_{\mathbb C}\mathrm{Hom}_K(\tau,X),\qquad
 X(\tau)=\sum_{f\in\mathrm{Hom}_K(\tau,X)} f(\tau)
$$
for the multiplicity and the isotypic space of an irreducible $`K`$-type $`\tau`$.
Write $`\chi_\xi`$ for the infinitesimal character of parameter $`\xi`$ and $`\chi_X`$ for that of $`X`$ when it exists.
All parabolic inductions are normalized.
For a compact highest weight $`\mu`$ let $`V_\mu`$ be its type and let $`\rho_c`$ be the half-sum of the positive compact roots.
Put
$$
\begin{aligned}
 \mathcal L(X)&=\left\{V_\mu:X(V_\mu)\ne0,\,
 \|\mu+2\rho_c\|^2=\min_{X(V_\eta)\ne0}\|\eta+2\rho_c\|^2\right\},\\
 X_{\le\mathfrak p}
 &=\sum_{\delta\in\mathcal L(X)}
 \left(X(\delta)+\sum_{\tau\subseteq\delta\otimes\mathfrak p}X(\tau)\right).
\end{aligned}
$$
The norm is induced by the Killing form on the semisimple part. A scalar degree is held fixed in entry 4.
For an invariant Hermitian form $`B`$, write
$$
 \mathrm{Indef}(B,W)\quad\Longleftrightarrow\quad
 \exists v,w\in W,\qquad B(v,v)>0>B(w,w).
$$
For a positive system with simple roots $`\Pi`$, the fundamental parallelepiped in the dominant real chamber is
$$
 \mathcal P=\{\Lambda:0\le\langle\Lambda,\alpha^\vee\rangle\le1
                   \text{ for every }\alpha\in\Pi\}.
$$
For a $`\theta`$-stable parabolic $`\mathfrak q=\mathfrak l+\mathfrak u`$ put
$`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$ and $`\rho(\mathfrak u)=\tfrac12\sum_{\alpha\in\Delta(\mathfrak u)}\alpha`$.
Write $`\mathcal L_S^{\mathfrak q}`$ and $`\mathcal R^S_{\mathfrak q}`$ for normalized left and right cohomological induction.
We say that $`X`$ has a [proper weakly good realization](../../../lean/AlgebraicFPP/WeaklyGood.lean#L33)
if there exist $`\mathfrak q\subsetneq\mathfrak g`$ and an irreducible Levi module $`Z`$ of infinitesimal character $`\xi`$ with
$$
 X\simeq\mathcal R^S_{\mathfrak q}(Z),\qquad
 \mathrm{Re}\,\langle\xi+\rho(\mathfrak u),\alpha^\vee\rangle\ge0
 \quad(\alpha\in\Delta(\mathfrak u)).
$$
The [left-induction formulation](../../../lean/AlgebraicFPP/LeftMain.lean#L40) gives the same condition.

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

- A. W. Knapp, [*Representation Theory of Semisimple Groups*](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=12), Princeton University Press (1986, repr. 2001), I.1 and Appendix C, pp. 713–718.
- A. W. Knapp, [*Lie Groups Beyond an Introduction*](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=427), 2nd ed., Birkhäuser (2002), §§VI.9–10, Theorems 6.88 and 6.96 and the enumeration beginning on p. 413.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L35 "ClassicalFPP.ABPTV.External.real_forms") · [Statement](../../../lean/AlgebraicFPP/ClassicalMatrixRealForms.lean#L58) · [Printed type](../../../lean/verification/axiom-statements.txt#L19) · [Justification](Justification.md#real-forms)

### 2. The good range

**Statement.** Suppose $`K_{\mathbb C}`$ is connected and the adjoint action is defined over $`\mathbb R`$.
Let $`\mathfrak q\subsetneq\mathfrak g`$ be $`\theta`$-stable with linearly reductive compact Levi.
For every irreducible Levi module $`Z`$ of infinitesimal character $`\xi`$,
$$
 \left(\forall\alpha\in\Delta(\mathfrak u),\,
       \mathrm{Re}\,\langle\xi+\rho(\mathfrak u),\alpha^\vee\rangle>0\right)
 \ \Longrightarrow\,
 \mathcal L^{\mathfrak q}_S(Z)\ \text{is nonzero and irreducible}.
$$

**References.**

- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=32), Princeton Mathematical Series **45** (1995), Theorem 0.50.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L13 "ClassicalFPP.ABPTV.External.good_range") · [Statement](../../../lean/AlgebraicFPP/ClassicalLeftInduction.lean#L20) · [Printed type](../../../lean/verification/axiom-statements.txt#L18) · [Justification](Justification.md#good-range)

## II. Complex and unitary groups

### 3. The complex classical case and its spherical specialization

**Statement.** (a) Let $`\mathfrak g_0`$ be a complex simple Lie algebra of type $`A,B,C`$ or $`D`$ considered over $`\mathbb R`$,
with the given maximal compact subgroup $`K`$.
Let $`X`$ be simple with a nondegenerate invariant Hermitian form $`B`$ and dominant real infinitesimal character $`\Lambda`$.
Assume that $`X`$ has no proper weakly good realization. Then
$$
 \bigl(\exists\,\alpha\in\Pi,\ \langle\Lambda,\alpha^\vee\rangle>1\bigr)
 \quad\Longrightarrow\quad
 \mathrm{Indef}(B,X_{\le\mathfrak p}).
$$

(b) Let $`J`$ be a simple spherical Hermitian module for $`\mathrm{GL}(s,\mathbb C)`$.
Put $`K=U(s)`$ and take a nondegenerate invariant form $`B`$ with $`B(v_0,v_0)>0`$ for some $`v_0\in J^K`$.
In the [two complex summands](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean#L33) let $`\xi`$ be the real infinitesimal parameter of the first.
Suppose
$$
 \xi_1\ge\cdots\ge\xi_s,\qquad
 \xi_{s+1-i}=-\xi_i,\qquad \nu_i=2\xi_i .
$$
Let $`\tau=\{D\in\mathrm{Mat}_s(\mathbb C):\mathrm{tr}\,D=0\}`$ with $`k\cdot D=kDk^{-1}`$.
For every $`1\le i<s`$,
$$
 \nu_i-\nu_{i+1}>2
 \quad\Longleftrightarrow\quad \xi_i-\xi_{i+1}>1
 \quad\Longrightarrow\quad \exists v\in J(\tau),\quad B(v,v)<0 .
$$
Here $`\mathfrak p\simeq\mathbb C I_s\oplus\tau`$ as a $`K`$-module.
Part (b) specifies the negative type and imposes no hypothesis excluding proper induction.

**References.**

- C.-P. Dong and K. D. Wong, [*Vogan’s FPP conjecture for complex Lie groups*](https://doi.org/10.1090/tran/9626), Trans. Amer. Math. Soc. **379** (2026), 867–884, Conjecture 2.7 and [its proof in §4](https://arxiv.org/pdf/2407.16512#page=11).
- For (b) see the [spherical case, p. 11 of the preprint](https://arxiv.org/pdf/2407.16512#page=11), which invokes D. Barbasch and D. Ciubotaru, *Spherical unitary principal series*, Pure Appl. Math. Q. **1** (2005), 755–789, Lemma 3.3, and *Whittaker unitary dual for affine graded Hecke algebras of type E*, Compos. Math. **145** (2009), 1563–1616, Lemma 3.2.

**Lean.** [Assumption (a) – Complex simple groups](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L38 "ClassicalFPP.ABPTV.External.complex_classical") · [Statement](../../../lean/AlgebraicFPP/ClassicalCases.lean#L27) · [Printed type](../../../lean/verification/axiom-statements.txt#L20) · [Justification](Justification.md#complex-parameters)

[Assumption (b) – Spherical adjoint type](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L15 "ClassicalFPP.SectionNine.External.complex_spherical") · [Statement](../../../lean/AlgebraicFPP/VoganAdjointCoordinates.lean#L51) · [Printed type](../../../lean/verification/axiom-statements.txt#L15) · [Justification](Justification.md#complex-parameters)

### 4. Unitary groups

**Statement.** Let $`n=p+q>0`$, $`G=U(p,q)`$, $`G_1=SU(p,q)`$ and $`K=U(p)\times U(q)`$.
The scalar circle and its intersection with $`G_1`$ are
$$
 Z=\{zI_n:|z|=1\},\quad G=ZG_1,\quad
 Z\cap G_1=\{\zeta I_n:\zeta^n=1\}.
$$
For each integer $`0\le a<n`$ let $`Y`$ be simple with nondegenerate invariant Hermitian form $`B`$.
Assume $`Y(zI_n)=z^a 1_Y`$ and let $`\Lambda`$ be its dominant real infinitesimal character on the traceless part.
In a [proper weakly good realization of degree $`a`$](../../../lean/AlgebraicFPP/ScalarCircleProper.lean#L28),
a proper $`\theta`$-stable parabolic $`\mathfrak q_1=\mathfrak l_1+\mathfrak u`$ of $`\mathfrak{sl}_n(\mathbb C)`$ is extended by
$$
 \mathfrak q=\mathfrak q_1\oplus\mathbb C I_n,\qquad
 K\cap L=Z\cdot(K\cap L_1),\qquad (zI_n)|_{\text{inducing module}}=z^a\,1 .
$$
If $`Y`$ has no such realization, then
$$
 \Lambda\notin\mathcal P\quad\Longrightarrow\quad
 \mathrm{Indef}(B,Y_{\le\mathfrak p}).
$$

**Application to $`G_1`$.** If $`X`$ is simple for $`G_1`$, its central character determines the unique $`0\le a<n`$ with
$`X(\zeta I_n)=\zeta^a 1_X`$ for all $`\zeta^n=1`$.
The extension and its differential are
$$
\begin{aligned}
 Y(zk)&=z^a X(k) &&(|z|=1,\ k\in K\cap G_1),\\
 dY(D+tI_n)&=dX(D)+at\,1_X &&(\mathrm{tr}\,D=0,\ t\in\mathbb C).
\end{aligned}
$$
Indeed $`(z,k)`$ and $`(z\zeta,\zeta^{-1}k)`$ give the same operator for $`\zeta^n=1`$. Tensoring by $`\det^h`$ replaces $`a`$ by $`a+nh`$.
[Descent of the first-level assertion](../../../lean/AlgebraicFPP/ScalarCircleFirstLevelRestriction.lean#L48) is proved in Lean.

**References.**

- K. D. Wong, [*On some conjectures of the unitary dual of $`U(p,q)`$*](https://doi.org/10.1016/j.aim.2024.109584), Adv. Math. **442** (2024), 109584, §§6–7, Lemma 7.2 and the proof of Conjecture 2.15, pp. 36–37.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L42 "ClassicalFPP.ABPTV.External.unitary_degrees") · [Statement](../../../lean/AlgebraicFPP/UnitaryDegrees.lean#L28) · [Printed type](../../../lean/verification/axiom-statements.txt#L23) · [Justification](Justification.md#the-scalar-circle)

## III. Hermitian forms and ordinary parameters

### 5. The Cartan involution

**Statement.** Let $`\mathfrak g_0=\mathfrak{so}(2a+\epsilon,2b+\delta)`$ be semisimple, with $`\epsilon,\delta\in\{0,1\}`$.
Take the connected compact pair of [§6](../../../lean/AlgebraicFPP/IntegralInvolutiveCriterion.lean#L20)
with the usual signature action, the compact Cartan of plane rotations, and the indicated lift of its torus.
For every simple module $`X`$ with real infinitesimal character, writing $`\pi`$ for the action and $`\theta`$ for the Cartan involution,
$$
\begin{aligned}
 &\exists\,B\ne0\ \text{invariant Hermitian on }X\\
 &\quad\Longleftrightarrow\,
 \exists\,T\in\mathrm{End}_{\mathbb C}(X),\qquad
 \begin{cases}
 T^2=1,\\
 T\pi(k)=\pi(k)T & (k\in K),\\
 T\,d\pi(D)=d\pi(\theta D)T & (D\in\mathfrak g).
 \end{cases}
\end{aligned}
$$

**References.**

- D. Davis and L. Mason-Brown, [*The FPP conjecture for real reductive groups*](https://arxiv.org/pdf/2411.01372#page=7), arXiv:2411.01372, Lemma 2.4.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L21 "ClassicalFPP.SectionSix.External.hermitian_involution") · [Statement](../../../lean/AlgebraicFPP/IntegralInvolutiveCriterion.lean#L20) · [Printed type](../../../lean/verification/axiom-statements.txt#L1) · [Justification](Justification.md#the-cartan-involution)

### 6. Fine types and ordinary induction

Write $`I^G_P(Z,\nu)=\mathrm{Ind}_P^G(Z\otimes e^\nu)`$ for normalized induction.
For $`H=TA`$ a maximally split Cartan, $`T`$ is its compact part and $`A`$ its split part.
A [fine representation at $`\eta`$](../../../lean/ClassicalFPP/OrdinaryFineCharacters.lean#L23)
is an irreducible finite-dimensional representation $`\gamma`$ of $`T`$ with
$`d\gamma(D)=\eta(D)1_\gamma`$ for every $`D\in\mathfrak t`$.
Write $`D_k`$ for the relative discrete series of $`\mathrm{GL}(2,\mathbb R)`$, $`k\ge2`$,
trivial on positive scalars and of least absolute circle degree $`k`$.
All lists below are multisets. Exponents on entries of a weight denote repetition.

**Statement.** (a) Let $`G_n=\mathrm{Sp}(2n,\mathbb R)`$ and $`K_n=U(n)`$.
For the retained factor of [Lemma 4.4](../../../paper/FPP_Classical.pdf#page=23) take $`s,j,b\ge0`$ and $`r=j+b`$.
After duality if necessary, the lowest weight and its compact parameter are
$$
\begin{aligned}
 n&=2s+r,\qquad \mu_0=(1^{s+j},0^b,(-1)^s),\\
 \alpha=\lambda_a(\mu_0)&=\bigl((\tfrac12)^s,0^r,(-\tfrac12)^s\bigr).
\end{aligned}
$$
On the zero block the lowest $`U(r)`$-type is $`\bigwedge^j\mathbb C^r`$.
For $`E_r=\{\mathrm{diag}(\epsilon_1,\ldots,\epsilon_r):\epsilon_i=\pm1\}`$ one has
$$
 \left.\bigwedge^j\mathbb C^r\right|_{E_r}
 =\bigoplus_{\substack{S\subseteq\{1,\ldots,r\}\\ |S|=j}}\chi_S,
 \qquad \chi_S(\epsilon)=\prod_{i\in S}\epsilon_i .
$$
The [classification assertion](../../../lean/ClassicalFPP/ExternalSymplecticClassification.lean#L31) has three parts.

1. **[Zero compact parameter](../../../lean/ClassicalFPP/ExternalFineLanglandsQuotient.lean#L133).**
Let $`Y`$ be irreducible for $`G_r`$ and let $`\delta`$ be any lowest $`U(r)`$-type of $`Y`$ with $`\lambda_a(\delta)=0`$.
For the split minimal parabolic $`E_r A N`$ there are a character $`\gamma`$ of $`E_r`$ and $`\nu\in\mathbb C^r`$ such that
$$
\begin{gathered}
 \mathrm{Hom}_{E_r}(\gamma,\delta|_{E_r})\ne0,\qquad
 \mathrm{Re}\,\nu_1\ge\cdots\ge\mathrm{Re}\,\nu_r\ge0,\\
 I^{G_r}_{E_r A N}(\gamma,\nu)\twoheadrightarrow Y,\qquad \chi_Y=\chi_{(0,\nu)}.
\end{gathered}
$$
In the exterior power above this means $`\gamma=\chi_S`$ for some $`|S|=j`$.

2. **[Real infinitesimal character](../../../lean/ClassicalFPP/ExternalRealFineLanglandsQuotient.lean#L43).**
Let $`s>0`$ and $`\mathfrak q=\mathfrak l+\mathfrak u`$ be the $`\theta`$-stable parabolic of $`\alpha`$.
For a simple $`X`$ with real infinitesimal character and lowest weight $`\mu`$ with $`\lambda_a(\mu)=\alpha`$,
let $`(Z,\delta_L)`$ be the inducing module and lowest $`K_n\cap L`$-type of Theorem 2.3. Thus
$$
 \mathrm{hw}(\delta_L)=\mu-2\rho(\mathfrak u\cap\mathfrak p).
$$
There exist $`TA\subset L`$, $`P=MAN`$ in $`G_n`$ with $`Z_{G_n}(A)=MA`$,
a fine $`\gamma`$ and a real $`\nu\in\mathfrak a_0^*`$ such that
$$
\begin{aligned}
 d\gamma&=(\alpha-\rho(\mathfrak u))|_{\mathfrak t}\,1_\gamma,
 &\mathrm{Hom}_T(\gamma,\delta_L|_T)&\ne0,\\
 \nu(\beta^\vee_{\mathfrak a})&\ge0\quad(\beta\in\Delta(\mathfrak n)),
 &I^L_{P\cap L}(\gamma,\nu)&\twoheadrightarrow Z .
\end{aligned}
$$
Here $`\beta^\vee_{\mathfrak a}`$ is the split projection of the coroot.
Let $`\rho_M`$ be the compact-Cartan half-sum for $`M`$ and $`\tau`$ the half-root character of Salamanca-Riba–Vogan, Proposition 4.2.
Then
$$
 d\tau=(\rho(\mathfrak u)-\rho_M)|_{\mathfrak t},\qquad
 d(\tau\otimes\gamma)=(\alpha-\rho_M)|_{\mathfrak t}\,1_\gamma .
$$
For every fine $`\gamma`$ with $`d\gamma=(\alpha-\rho(\mathfrak u))|_{\mathfrak t}\,1_\gamma`$, let $`\Delta_\gamma`$
be the compact-Cartan induction of $`\tau\otimes\gamma`$ in $`M`$, extended trivially over $`A`$.
Then $`\Delta_\gamma`$ is irreducible and admissible. For every [dominant exponent](../../../lean/ClassicalFPP/ExternalDiscreteSeriesInduction.lean#L150) $`\nu`$,
$$
 I^L_{P\cap L}(\gamma,\nu)\twoheadrightarrow Z
 \quad\Longrightarrow\quad I^{G_n}_P(\Delta_\gamma,\nu)\twoheadrightarrow X .
$$

3. **[Plane factors](../../../lean/ClassicalFPP/ExternalLinearDiscreteSeriesClassification.lean#L81).**
In the linear coordinates
$$
 MA\simeq\mathrm{GL}(2,\mathbb R)^s\times\mathrm{GL}(1,\mathbb R)^r,\qquad
 \alpha|_{\text{each plane}}=\rho_M|_{\text{plane}}=(\tfrac12,-\tfrac12),
$$
let $`\chi`$ be a character of the compact Levi, trivial on squares, with
$`(\tau\otimes\gamma)(t)=\chi(t)1_\gamma`$ for every $`t\in T`$ trivial on all planes.
Then
$$
 \Delta_\gamma\simeq
 \bigl(D_2^{\boxtimes s}\boxtimes\mathbf1^{\boxtimes r}\bigr)\otimes\chi .
$$
For $`\mu_0`$ the resulting coefficient before real twists is
$`D_2^{\boxtimes s}\boxtimes\mathrm{sgn}^{\boxtimes j}\boxtimes\mathbf1^{\boxtimes b}`$
up to permutation of the lines.

**(b) Split symplectic quotient.** Let $`Y`$ be an irreducible $`G_n`$-module with real infinitesimal character and
[fine data](../../../lean/ClassicalFPP/ExternalSymplecticParameters.lean#L114)
$`(C,\mathcal P,\mathcal E)`$ at a lowest type. Here $`C`$ lists the unpaired compact entries,
$`\mathcal P`$ the positive plane centers and their real twists, and $`\mathcal E`$ the line parities and their twists.
Let $`m,R,j,b,A\ge0`$ and put $`n=m+2R+j+b`$.
Fix $`k_i\ge2`$ and $`t_i,x_\ell\ge0`$. Set
$$
 b_\ell=\begin{cases}
 A&1\le\ell\le j,\\
 \max(A-1,0)&j<\ell\le j+b .
 \end{cases}
$$
Assume equality of the following multisets of **pairs**, including multiplicities,
$$
\begin{aligned}
 C&=\{1,\ldots,m\},\\
 \mathcal P&=\{((k_i-1)/2,t_i):1\le i\le R\},\\
 \{((-1)^{m+e},x):(e,x)\in\mathcal E\}
 &=\{((-1)^{b_\ell},x_\ell):1\le\ell\le j+b\}.
\end{aligned}
$$
Let $`H`$ be the scalar holomorphic discrete series of $`G_m`$ of lowest weight $`((m+1)^m)`$, with $`H=\mathbf1`$ if $`m=0`$.
For every placement of the blocks and every positive flag order $`g`$ with distinct entries satisfying
$`g_i<g_h\Rightarrow z_i\le z_h`$, where $`z=(t,x)`$, one has
$$
 \mathrm{Ind}_{P_g}^{G_n}\left(
 \left(\boxtimes_{i=1}^{R}D_{k_i}|\det|^{t_i}\right)
 \boxtimes\left(\boxtimes_{\ell=1}^{j+b}\mathrm{sgn}^{b_\ell}|\cdot|^{x_\ell}\right)
 \boxtimes H\right)\twoheadrightarrow Y .
$$

**(c) Orthogonal quotient.** Let $`G'`$ be the projected integral factor of §6, of signature $`(c+d,c)`$ up to interchange, with trivial common full rotation.
Let $`Y`$ be simple with lowest compact type $`\mathbf1\boxtimes V_\lambda`$. Suppose
$$
\begin{gathered}
 c=2r+f,\quad f>0,\quad 0\le2j\le f,\qquad
 \lambda=(\ell_1,\ldots,\ell_r,1^j,0^{\lfloor c/2\rfloor-r-j}),\\
 2\le\ell_a\le d+1,\qquad \ell_a\ge\ell_{a'}\quad(1\le a<a'\le r),\\
 h_a=(\ell_a-1)/2,\quad y_a\ge0\ (1\le a\le r),\quad x_i\ge0\ (1\le i\le f).
\end{gathered}
$$
Take the [projected pair](../../../lean/AlgebraicFPP/IntegralProjectedPair.lean#L38) on a nonzero multiple of $`Y`$.
In the signed coordinates of [Lemma 6.3](../../../paper/FPP_Classical.pdf#page=40),
suppose that the content and the shifted character have the following [common indexing](../../../lean/ClassicalFPP/SectionSixRetainedCoordinates.lean#L82),
with $`b_h=h+(d\bmod2)/2`$.
$$
\begin{aligned}
 \text{line }i &: (0,\epsilon_i x_i),\qquad \epsilon_i=\pm1,\qquad 1\le i\le f,\\
 \text{plane }a &: (h_a,h_a+y_a),\ (h_a,h_a-y_a),\qquad 1\le a\le r,\\
 \text{compact remainder} &: (b_h,b_h),\qquad 0\le h<\lfloor d/2\rfloor .
\end{aligned}
$$
There are an orthogonal frame and $`S\subseteq\{1,\ldots,f\}`$, $`|S|=j`$, for which every positive flag order
refining the weak order of these twists gives a quotient
$$
 \mathrm{Ind}_{P}^{G'}\left(
 \left(\boxtimes_{a=1}^{r} D_{\ell_a}|\det|^{y_a}\right)
 \boxtimes\left(\boxtimes_{i=1}^{f}\mathrm{sgn}^{\mathbf1_S(i)}|\cdot|^{x_i}\right)
 \boxtimes\mathbf1_{\mathrm{SO}(d)}
 \right)\twoheadrightarrow Y .
$$

**References.**

- S. Salamanca-Riba and D. A. Vogan, Jr., [*On the classification of unitary representations of reductive Lie groups*](https://arxiv.org/pdf/math/9811189#page=22), Ann. of Math. **148** (1998), 1067–1133, Propositions 4.1(c), 4.2 and Theorem 4.3, pp. 1088–1090.
- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).
- (a) A. W. Knapp, [*Representation Theory of Semisimple Groups*](https://www.math.stonybrook.edu/~aknapp/books/brown/repthy2-frontmatter.pdf#page=12), Princeton University Press (1986, repr. 2001), Chapters VI, XII and XV.

**Lean.** [Assumption (a) – Fine and discrete data](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L59 "ClassicalFPP.ABPTV.External.symplectic_classification") · [Statement](../../../lean/ClassicalFPP/ExternalSymplecticClassification.lean#L31) · [Printed type](../../../lean/verification/axiom-statements.txt#L27) · [Justification](Justification.md#fine-parameters)

[Assumption (b) – Split symplectic quotient](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L63 "ClassicalFPP.ABPTV.External.split_correspondence") · [Statement](../../../lean/ClassicalFPP/ExternalSymplecticParameters.lean#L196) · [Printed type](../../../lean/verification/axiom-statements.txt#L28) · [Justification](Justification.md#fine-parameters)

[Assumption (c) – Orthogonal quotient](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L25 "ClassicalFPP.SectionSix.External.ordinary_quotient") · [Statement](../../../lean/AlgebraicFPP/IntegralParameterCorrespondence.lean#L52) · [Printed type](../../../lean/verification/axiom-statements.txt#L2) · [Justification](Justification.md#the-retained-orthogonal-factor)

### 7. Quaternionic symplectic parameters

**Statement.** Let $`G=\mathrm{Sp}(s+m,s)`$ and let $`J`$ be simple.
Take $`k_i\in\mathbb Z_{\ge0}`$, $`x_i\in\mathbb R_{\ge0}`$, and put $`a_i=(k_i+1)/2`$ for $`1\le i\le s`$.
For a [lowest-type correspondent](../../../lean/ClassicalFPP/ExternalQuaternionicParameters.lean#L44) of $`J`$
write $`c^+,c^-`$ for the two content rows, $`c=(c^+,c^-)`$ and $`v`$ for the real shifted parameter.
Suppose
$$
\begin{aligned}
 \{c^+_j\}&=\{1,\ldots,m\}\sqcup\{a_i:1\le i\le s\},&
 \{c^-_j\}&=\{a_i:1\le i\le s\},\\
 \{(c_j,v_j-c_j)\}
 &=\{(h,0):1\le h\le m\}
 \sqcup\bigsqcup_{i=1}^s\{(a_i,x_i),(a_i,-x_i)\}.
\end{aligned}
$$
For $`q\in\mathbb H^\times`$ use the complex two-dimensional realization and define
$$
\begin{aligned}
 \mathrm{Nrd}(q)&=q\bar q,\qquad u(q)=q/\sqrt{\mathrm{Nrd}(q)}\in\mathrm{Sp}(1),\\
 \sigma_{k,x}(q)&=\mathrm{Nrd}(q)^x\,\mathrm{Sym}^k(u(q))
 =\mathrm{Nrd}(q)^{x-k/2}\,\mathrm{Sym}^k(q).
\end{aligned}
$$
For a signed permutation $`a=(\pi,\varepsilon)\in S_s\times\{\pm1\}^s`$ put
$`k_i^a=k_{\pi^{-1}(i)}`$ and $`x_i^a=\varepsilon_i x_{\pi^{-1}(i)}`$.
For the flag parabolic $`P`$ with Levi $`(\mathbb H^\times)^s\times\mathrm{Sp}(m)`$ one has
$$
 \exists a,\qquad
 J\preccurlyeq
 \mathrm{Ind}_{P}^{G}\left(
     \left(\boxtimes_{i=1}^s\sigma_{k_i^a,x_i^a}\right)
     \boxtimes\mathbf1_{\mathrm{Sp}(m)}\right).
$$
Here $`\preccurlyeq`$ denotes occurrence as an irreducible subquotient. The pair $`(k_i+1,2x_i)`$
is in the convention of Li–Paul–Tan–Zhu, including $`x_i=0`$.

**References.**

- J.-S. Li, A. Paul, E.-C. Tan and C.-B. Zhu, [*The explicit duality correspondence of $`(\mathrm{Sp}(p,q),\mathrm O^*(2n))`$*](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=6), J. Funct. Anal. **200** (2003), 71–100, §2.2, (2.9), Definition 2.10 and (2.11), pp. 76–77. See also [(5.7), pp. 90–91](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/01/Explicity-duality-correspondence-JFA-2003.pdf#page=20).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L72 "ClassicalFPP.ABPTV.External.symplectic_correspondence") · [Statement](../../../lean/ClassicalFPP/ExternalQuaternionicParameters.lean#L73) · [Printed type](../../../lean/verification/axiom-statements.txt#L31) · [Justification](Justification.md#quaternionic-parameters)

## IV. Associated parabolics and tempered summands

### 8. Normalized standard intertwining operators

**Statement.** Let $`P=MN_P`$ and $`Q=MN_Q`$ have the same Levi subgroup $`M`$.
For an inducing module $`Z`$ write $`I_P(\nu)=I_P^G(Z,\nu)`$, and identify inducing spaces in the compact realization.
Set
$$
\begin{aligned}
 \Sigma(P,Q)&=\{\alpha:\mathfrak g_\alpha\subseteq
               \mathfrak n_P\cap\overline{\mathfrak n}_Q\},\\
 C(P,Q)&=\{\nu:\mathrm{Re}\,\nu(\alpha^\vee)\ge0
                         \ \text{for all }\alpha\in\Sigma(P,Q)\},\\
 e_{P,\nu}&:I_P(\nu)\longrightarrow Z,\qquad f\longmapsto f(1).
\end{aligned}
$$
Here $`\overline{\mathfrak n}_Q`$ is the opposite radical.
In each family below there exist normalized regular values, including on the walls,
$$
\begin{gathered}
 A_{Q\mid P}(\nu):I_P(\nu)\longrightarrow I_Q(\nu)
 \qquad(\nu\in C(P,Q)),\\
 A_{P\mid P}(\nu)=1,\qquad
 A_{R\mid Q}(\nu)A_{Q\mid P}(\nu)=A_{R\mid P}(\nu)
\end{gathered}
$$
whenever all three values are regular. For $`\nu,\nu'`$ regular for the same ordered pair, suppose
$$
 \nu(\alpha^\vee)=\nu'(\alpha^\vee)\quad(\alpha\in\Sigma(P,Q)),\qquad
 e_{P,\nu'}j_P=e_{P,\nu},
$$
where $`j_P:I_P(\nu)\to I_P(\nu')`$ is a $`K`$-map. In (a) the identity is
$$
 e_{Q,\nu'} A_{Q\mid P}(\nu')j_P=e_{Q,\nu} A_{Q\mid P}(\nu).
$$
In (b) and (c), for every $`K`$-map $`j_Q`$ with $`e_{Q,\nu'}j_Q=e_{Q,\nu}`$, it is
$$
 A_{Q\mid P}(\nu')j_P=j_Q A_{Q\mid P}(\nu).
$$

In the formulas in stages, $`U_0`$ denotes induction at exponent zero inside the larger Levi,
$`F,F'`$ are normalized outer induction for opposite parabolics, and
$`e:I_P(\nu)\xrightarrow{\sim} F(U_0)`$ preserves evaluation.
We write $`i:T\to U_0`$ for the inclusion of a simple summand with a retraction $`r`$, so $`ri=1_T`$.

**(a) Split symplectic group.** Let $`G=\mathrm{Sp}(2n,\mathbb R)`$.
Take real parameters and [split flags](../../../lean/ClassicalFPP/SplitKnappSteinValues.lean#L171)
with surjective restriction of compact coordinate rings and discrete coefficients modulo the split center.
For any common outer induction, write $`e_P,e_Q`$ for the two isomorphisms in stages,
$`E_P,E_Q`$ for outer evaluation and $`\epsilon_P,\epsilon_Q`$ for inner evaluation.
There exists an intertwiner $`B`$ between the inner inductions such that
$$
 E_Q e_Q A_{Q\mid P}=B E_P e_P,\qquad
 \epsilon_Q Bv=\epsilon_P v\quad(v\in W).
$$
The second equality uses the following spaces $`W`$ in the unreflected compact realization.

- [Circle exchange](../../../lean/ClassicalFPP/SplitFlagCircleNormalization.lean#L112).
  For each $`a\in\{-1,0,1\}`$ with half-turn acting on $`Z`$ by $`(-1)^a`$,
  $`W=\ker(d\pi(H)-a)`$, where $`H`$ measures the integral circle weights.
- [Plane and line exchange](../../../lean/ClassicalFPP/SplitFlagPlaneNormalization.lean#L88).
  For every finite-dimensional compact module $`U=\bigoplus_{|t|\le2}U_t`$ graded by the plane circle,
  $`W=f(U)`$ for every compact intertwiner $`f`$ into the inner induction.

For $`Q=\bar P`$ group the equal exponents of $`\nu`$, so that the inner exponent is zero.
There are an isomorphism $`e':F'(U_0)\to I_{\bar P}(\nu)`$ and a map $`B:F(U_0)\to F'(U_0)`$ with
$$
\begin{aligned}
 A_{\bar P\mid P}(\nu)&=e' B e,\\
 \forall\,i:T\hookrightarrow U_0,\quad
 &\exists\,0\ne B_T:F(T)\to F'(T),\qquad
 B F(i)=F'(i)B_T .
\end{aligned}
$$
[Restriction to the summand](../../../lean/ClassicalFPP/SplitLongRestriction.lean#L58)
is part of (a). The image of $`B_T`$ is described in entry 10.

**(b) Quaternionic symplectic group.** Take $`G=\mathrm{Sp}(s+m,s)`$, any degrees $`k_i\ge0`$,
and any family of real exponents $`x_i`$. In the chamber $`a=(\pi,\varepsilon)`$ of entry 7 put
$`c_i=\varepsilon_i x_{\pi^{-1}(i)}`$. Write $`I_a`$ for the resulting module and $`e_a`$ for evaluation in the common coefficient.
For an adjacent exchange or a change of the first sign ($`s>0`$) let $`\mathfrak h`$ be the complexified Lie algebra
of $`\mathrm{GL}(2,\mathbb H)`$ on the two lines or of $`\mathrm{Sp}(m+1,1)`$ at the end, respectively.
For the corresponding chamber $`b`$ define the [restriction](../../../lean/ClassicalFPP/SectionFiveQuaternionicRankOneRestriction.lean#L80) by
$$
 r_{\mathfrak h,a}(v)(D)=e_a(Dv)\qquad(D\in U(\mathfrak h)).
$$
At every regular value one has
$$
 \ker r_{\mathfrak h,a}\subseteq
 \ker\bigl(r_{\mathfrak h,b} A_{b\mid a}\bigr).
$$
If $`0\le c_1\le\cdots\le c_s`$, put $`\bar a=(\pi,-\varepsilon)`$.
For each decomposition in stages and every simple summand as above, the map
$$
 B_T=A_{\bar a\mid a}\,e^{-1}F(i):F(T)\longrightarrow I_{\bar a}
$$
satisfies the [image, kernel, and lowest-type assertions](../../../lean/AlgebraicFPP/Symplectic/PositiveLanglandsStage.lean#L29)
of entry 10 with $`X=F(T)`$ and $`J=\mathrm{im}\,B_T`$.

**(c) Integral orthogonal parameters.** Use the flags and coefficient $`Z`$ of 6(c), with $`f>0`$ lines and $`r`$ planes.
For blocks of dimensions $`m_i=1,2`$ and a joint root $`\beta=\sum_i\beta_i e_i`$ of the split block action, the [coroot](../../../lean/AlgebraicFPP/IntegralFlagCoroot.lean#L43)
and the determinant parameter are
$$
 (\beta^\vee)_i=\frac{2\beta_i/m_i}{\sum_j\beta_j^2/m_j},
 \qquad \eta_z(h)=\sum_i m_i z_i h_i .
$$
Use all complex linear parameters in $`C(P,Q)`$, with equality of the **complex** values on crossed coroots.

There is a basis $`(w_t)`$ of $`Z`$ indexed by $`t\in(\{+,-\}\times\mathbb Z_{\ge0})^r`$.
For every real $`z`$ in the chamber, adjacent flags as below, $`k\in K`$ and index $`t`$,
there are restriction maps $`R_P,R_Q`$ to the two rank-one inductions, an operator $`B_u`$ between them
and a linear functional $`\ell`$ on the source such that
$$
 R_Q A_{Q\mid P}(\eta_z)=B_u R_P,\qquad
 w_t^*\bigl(e_{P,\eta_z}(kv)\bigr)=\ell(R_P v)\quad(v\in I_P(\eta_z)).
$$
Here $`w_t^*`$ is the coordinate functional. The [wall evaluations](../../../lean/AlgebraicFPP/IntegralWallEvaluation.lean#L28)
use the following normalizations.

- [Two lines](../../../lean/AlgebraicFPP/IntegralFlagTwoLines.lean#L30), $`u=z_i\pm z_j`$.
  In circle degree $`a+2h`$, $`a\in\{0,1\}`$, $`h\in\mathbb Z`$, write $`v_h`$ for the basis vector. Then
$$
 E^\pm_u v_h=\tfrac12(1+u\pm(a+2h))v_{h\pm1},\qquad
 B_u v_0=v_0,\qquad B_u E^\pm_u=E^\pm_{-u} B_u .
$$

- [Line and plane $`a`$](../../../lean/AlgebraicFPP/IntegralFlagThreeAxes.lean#L25), $`u=z_i\pm z_a`$.
  For the two opposed actions with exponent difference $`\pm u`$,
  $`B_u\,d\pi(D)=d\pi^{\mathrm{opp}}(D)B_u`$ and $`B_u f=f`$ for every compact intertwiner
  $`f`$ from the $`\mathrm{SO}(3)`$-type of dimension $`2\ell_a+1`$.
- [Line and compact remainder](../../../lean/AlgebraicFPP/IntegralFlagSpherical.lean#L24), $`u=z_i`$, $`d>0`$.
  On the spherical induction with fixed vector $`v_0`$ and split generator $`H`$,
  $`B_uv_0=v_0`$, $`B_u\pi(k)=\pi(k)B_u`$ for compact $`k`$, and $`B_u d\pi_u(H)=d\pi_{-u}(H)B_u`$.

For $`x`$ the vector of all block exponents, take the indicator $`s`$ of any subset of line blocks.
The positive flag order $`a`$ must satisfy, on signed indices $`p,q`$ with $`w_{\pm i}(z)=\pm z_i`$,
$$
 w_p(a)<w_q(a)\quad\Longrightarrow\quad
 w_p(x)\le w_q(x),\quad w_p(s)\le w_q(s).
$$
Put $`y=x+s`$ and group the blocks of equal $`y_i`$. For $`t\ge0`$ take $`z=x+ts`$ on the [same open face](../../../lean/AlgebraicFPP/PrincipalFixedRoots.lean#L18) as $`y`$.
Equivalently, the vanishing roots among $`e_i\pm e_j`$ ($`i\ne j`$) and, for $`d>0`$, $`e_i`$ are unchanged and the weak order is unchanged.

Assume $`\dim\mathrm{End}(U_0)<\infty`$ and every inclusion of a submodule into $`U_0`$ splits, as follows from entry 11.
There are isomorphisms $`u_0:U_0\to U'_0`$, $`e':F'(U'_0)\to I_{\bar P}(\eta_z)`$ and an outer integral
$`B:F(U_0)\to F'(U_0)`$ such that
$$
 A_{\bar P\mid P}(\eta_z)=e'\,F'(u_0)\,B\,e .
$$
For each inclusion $`i:T\hookrightarrow U_0`$ with $`T`$ simple there is a map $`B_T:F(T)\to F'(T)`$
satisfying the image and kernel assertions of entry 10, including retention of every lowest type.

**Normalization in (c).** Put $`B_{U_0}=B`$. For $`V=U_0,T`$ there are [families](../../../lean/AlgebraicFPP/IntegralPositiveRestriction.lean#L45)
$`B_V(\zeta):F(V)\to F'(V)`$, $`\zeta\in\mathbb C`$, with $`B_V(0)=B_V`$.
Write $`P^V_{\zeta,n,k}`$ and $`Q^V_k`$ for the evaluations of source and target sections at $`nk`$ and $`k`$.
For each compact point $`k`$, each $`v\in F(V)`$ and each test functional $`\ell`$ on $`V`$, set
$$
 b^V_{\ell,k,v}(\zeta)=\ell\bigl(Q^V_k B_V(\zeta)v\bigr).
$$
The $`Q^V_k`$ followed by the tests separate points. Each coefficient $`b^V_{\ell,k,v}`$ is meromorphic on
$`\mathbb C`$ and continuous at $`0`$. Near a common point $`\zeta_0`$ one has the [integral formula](../../../lean/AlgebraicFPP/WeakIntegralFamily.lean#L27)
$$
 c_V(\zeta)b^V_{\ell,k,v}(\zeta)
 =\int_N\ell\bigl(P^V_{\zeta,n,k}v\bigr)\,dn,\qquad c_V(\zeta)\ne0.
$$
For $`u=i`$ or $`u\in\mathrm{End}(U_0)`$, write $`V`$ for its domain. The tests on $`U_0`$ pull back to tests on $`V`$, and
$$
 P^{U_0}_{\zeta,n,k}F(u)=uP^V_{\zeta,n,k},\qquad
 Q^{U_0}_kF'(u)=uQ^V_k.
$$
Either $`c_T=c_{U_0}`$ or there exist $`v\in F(T)`$, $`w\in F'(T)`$ with [common normalization](../../../lean/AlgebraicFPP/WeakIntegralNormalization.lean#L28)
$$
 B_T(\zeta)v=w,\qquad B_{U_0}(\zeta)F(i)v=F'(i)w\ne0
 \quad(\zeta\text{ near }\zeta_0).
$$
**Consequence.** The [restriction in stages](../../../lean/AlgebraicFPP/IntegralInnerOpposition.lean#L58) at $`\zeta=0`$ is
$$
 A_{\bar P\mid P}(\eta_z)e^{-1}F(i)=e'F'(u_0 i)B_T .
$$

**References.**

- A. W. Knapp and E. M. Stein, [*Intertwining operators for semisimple groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27), Invent. Math. **60** (1980), 9–84, Theorem 6.6, [Proposition 7.5 and (7.10)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=36), [Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=43).
- J. Arthur, [*Intertwining operators and residues I. Weighted characters*](https://www.claymath.org/library/cw/arthur/pdf/28.pdf#page=10), J. Funct. Anal. **84** (1989), 19–84, Theorem 2.1, (R2)–(R4), (R6)–(R7), pp. 28–29.
- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83). For (b) and (c) see also [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).

**Lean.** [Assumption (a) – Split symplectic group](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L51 "ClassicalFPP.ABPTV.External.split_integrals") · [Statement](../../../lean/ClassicalFPP/SplitKnappSteinValues.lean#L171) · [Printed type](../../../lean/verification/axiom-statements.txt#L25) · [Justification](Justification.md#associated-parabolics)

[Assumption (b) – Quaternionic symplectic group](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L68 "ClassicalFPP.ABPTV.External.quaternionic_integrals") · [Statement](../../../lean/ClassicalFPP/SectionFiveQuaternionicKnappSteinInput.lean#L157) · [Printed type](../../../lean/verification/axiom-statements.txt#L30) · [Justification](Justification.md#associated-parabolics)

[Assumption (c) – Integral orthogonal parameters](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L35 "ClassicalFPP.SectionSix.External.normalized_integrals") · [Statement](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L80) · [Printed type](../../../lean/verification/axiom-statements.txt#L9) · [Justification](Justification.md#associated-parabolics)

### 9. Relative lowest degrees

**Statement.** Let $`G=\mathrm{Sp}(2n,\mathbb R)`$, where $`n=m+2R+j+b>0`$.
Let $`P_1,P_2`$ be opposite parabolics in a Levi subgroup $`L_y`$ of $`G`$ with common Levi
$$
 M=\mathrm{GL}(2,\mathbb R)^R\times\mathrm{GL}(1,\mathbb R)^{j+b}
     \times\mathrm{Sp}(2m,\mathbb R).
$$
Fix $`a,A\in\mathbb Z_{\ge0}`$ with $`A>m`$ and integers $`k_i\ge2`$ for $`1\le i\le R`$.
Write $`D_{k_i}`$ for the discrete series modulo the split center with least absolute circle degree $`k_i`$.
Let $`H_A`$ be irreducible unitary for $`\mathrm{Sp}(2m,\mathbb R)`$. Assume that $`0\ne v_A\in H_A`$ satisfies
$$
 kv_A=(\det k)^A v_A\quad (k\in U(m)),\qquad
 \begin{pmatrix}0&0\\ C&0\end{pmatrix}v_A=0\quad(C=C^{\mathsf t}).
$$
Put
$$
\begin{aligned}
 b_\ell&=\begin{cases}
 a&1\le\ell\le j,\\
 \max(a-1,0)&j<\ell\le j+b,
 \end{cases}\\
 Z&=(D_{k_1}\boxtimes\cdots\boxtimes D_{k_R})
 \boxtimes(\mathrm{sgn}^{b_1}\boxtimes\cdots\boxtimes\mathrm{sgn}^{b_{j+b}})
 \boxtimes H_A .
\end{aligned}
$$
Identify the two inducing modules by $`M`$-isomorphisms $`j_i:Z_i\to Z`$.
For a common real exponent $`\nu`$ put $`I_i=I_{P_i}^{L_y}(Z_i,\nu)`$ and $`e_i(f)=f(1)`$.
Assume $`\langle\nu,\alpha^\vee\rangle>0`$ on the roots of the radical of $`P_1`$.

Label each signed axis of the defining representation by its block $`+p,-p`$ or by $`0`$ on the symplectic factor.
Let $`d,y`$ be the diagonal gradings defining $`P_1`$ and $`L_y`$. Write $`w_i`$ for the weight of axis $`i`$ and $`b(i)`$ for its label.
For a set $`D`$ of ordered label pairs put $`\mathcal C(D)=\{(i,j):(b(i),b(j))\in D\}`$.
For a line $`p`$ and a distinct line or plane $`q`$ set
$$
\begin{aligned}
 C&=\{(i,j):w_i(d)<w_j(d),\ w_i(y)=w_j(y)\},\\
 C^-_{pq}&=\mathcal C\bigl(\{(-p,-q),(+q,+p)\}\bigr),\\
 C^+_{pq}&=\mathcal C\bigl(\{(-p,+q),(-q,+p)\}\bigr),\\
 C_p&=\mathcal C\bigl(\{(-p,0),(0,+p),(-p,+p)\}\bigr).
\end{aligned}
$$
Let $`W\subseteq I_1`$ be the sum of the following [compact subspaces](../../../lean/ClassicalFPP/SplitRankOneCompactTypes.lean#L87), with all other factors unrestricted.

1. **Two lines, $`C=C^\pm_{pq}`$.** Take the circle weight spaces of degrees
$$
 t\in\begin{cases}
 \{0\}& b_p+b_q\equiv0\pmod 2,\\
 \{-1,1\}& b_p+b_q\equiv1\pmod 2.
 \end{cases}
$$

2. **A line and plane $`i`$, $`C=C^\pm_{pi}`$.** Take the $`\mathrm{SO}(3)`$-type of degree
$$
 t=\min\{\ell\ge0:\exists s\in\mathbb Z_{\ge0},\ k_i+2s\le\ell\}=k_i,
 \qquad \dim V_t=2t+1 .
$$

3. **The symplectic end, $`C=C_p`$.** Take the $`U(m+1)`$-type $`\det^A\otimes(\mathbb C^{m+1})^*`$ of highest weight
$`\lambda=(A,\ldots,A,A-1)`$ under the [two conditions](../../../lean/ClassicalFPP/SplitActiveDegrees.lean#L61)
$$
\begin{gathered}
 N_m(\eta)=\sum_{i=1}^{m+1}(\eta_i+m+2-2i)^2,\\
 A-1\equiv b_p\pmod 2,\qquad
 N_m(\lambda)=
 \min_{\substack{\eta\in\mathbb Z^{m+1}\\\eta_i\ge A\ (1\le i\le m)}}N_m(\eta).
\end{gathered}
$$

For every nonzero intertwiner $`T:I_1\to I_2`$ one has
$$
 \exists c_T\in\mathbb C^\times\quad
 \forall v\in W,\qquad j_2 e_2(Tv)=c_T\,j_1 e_1(v).
$$

**References.**

- A. W. Knapp and E. M. Stein, [*Intertwining operators for semisimple groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27), Invent. Math. **60** (1980), 9–84, Theorem 6.6, [Proposition 7.5 and (7.10)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=36), [Theorem 8.4 and Proposition 8.5](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=43).
- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83) and the [odd circle calculation, pp. 62–63](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=62).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L47 "ClassicalFPP.ABPTV.External.relative_scalar") · [Statement](../../../lean/ClassicalFPP/SplitLowestScalar.lean#L87) · [Printed type](../../../lean/verification/axiom-statements.txt#L24) · [Justification](Justification.md#the-relative-scalar)

### 10. The positive standard image

**Statement.** Let $`G=\mathrm{Sp}(2n,\mathbb R)`$ and $`P=LN`$.
Let $`P_0\subseteq P`$ be a finer parabolic with discrete coefficient $`Z`$ modulo the split center.
Form the normalized induction at exponent zero in $`L`$. Fix a simple summand $`T`$ and a retraction
$$
 U_0=I^{L}_{P_0\cap L}(Z,0),\qquad
 T\xrightarrow{\ i\ }U_0\xrightarrow{\ r\ }T,\qquad ri=1_T .
$$
Let $`c`$ define $`P`$ and let $`\nu`$ be a real exponent on the split center of $`L`$. In signed diagonal coordinates assume
$$
 w_i(c)<w_j(c)\quad\Longleftrightarrow\quad w_i(\nu)<w_j(\nu)
 \qquad\text{for all signed axes }i,j .
$$
Thus $`\langle\nu,\alpha^\vee\rangle>0`$ for $`\alpha\in\Delta(\mathfrak n)`$, with equality allowed inside $`L`$.
Put $`X=I^G_P(T,\nu)`$ and $`X'=I^G_{\bar P}(T,\nu)`$.
For every $`0\ne B\in\mathrm{Hom}_{G}(X,X')`$ put $`J=\mathrm{im}\,B`$.
Write $`\widehat K`$ for the irreducible compact types and $`\mathcal L(X)`$ for the lowest ones in $`X`$.
Then the [positive image assertion](../../../lean/ClassicalFPP/SectionThreeAlgebraicTemperedSelection.lean#L326) is
$$
\begin{aligned}
 &J\ \text{irreducible},\qquad
 \dim\mathrm{Hom}_K(\tau,J)<\infty &&(\tau\in\widehat K),\\
 &\ker q=\ker B,\qquad Y\simeq X/\ker B\simeq J
 &&(q:X\twoheadrightarrow Y,\ Y\ \text{irreducible}),\\
 &\mathcal L(X)\ne\varnothing,\qquad
 \mathrm{Hom}_K(\tau,J)\ne0 &&(\tau\in\mathcal L(X)).
\end{aligned}
$$
**References.**

- J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33), [Proposition 14.2 and (14.3)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=83).

**Lean.** [External assumption](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L55 "ClassicalFPP.ABPTV.External.split_image") · [Statement](../../../lean/ClassicalFPP/SplitPositiveImage.lean#L69) · [Printed type](../../../lean/verification/axiom-statements.txt#L26) · [Justification](Justification.md#the-positive-image)

### 11. Unitary induction on a face

**Statement.** Use the orthogonal coefficient $`Z`$, the finer parabolic $`P`$, and the block exponents $`x`$ of 8(c).
Let $`I`$ be any subset of the real lines and put $`s_i=1`$ on $`I`$, $`s_i=0`$ on the other blocks.
Suppose the flag order refines both $`x`$ and $`s`$ as in 8(c). For the split element $`H(y)`$ of block coordinates $`y`$, put
$$
 y=x+s,\qquad L_y=Z_G(H(y)),\qquad
 K_y=K\cap L_y,\qquad U_y=I^{L_y}_{P\cap L_y}(Z,0).
$$
Thus the common twist on each group of equal exponents, including the zero block, is omitted in $`U_y`$.
Then $`U_y`$ is a Harish–Chandra module. Write $`\mathfrak l_y`$ for the complexified Lie algebra of $`L_y`$.
There are a conjugate-linear Lie algebra involution of $`\mathfrak l_y`$ and an algebraic real structure on $`K_{y,\mathbb C}`$,
both denoted by $`\gamma`$, such that
$$
 \gamma(\mathrm{Ad}(k)D)=\mathrm{Ad}(\gamma(k))\gamma(D),\qquad
 \gamma|_{\mathfrak k_y}=d(\gamma|_{K_{y,\mathbb C}}).
$$
For this conjugation there exists a Hermitian form $`h`$ on $`U_y`$ satisfying
$$
\begin{aligned}
 h(v,v)&>0 &&(v\ne0),\\
 h(Dv,w)+h(v,\gamma(D)w)&=0 &&(D\in\mathfrak l_y),\\
 h(\gamma(k)v,kw)&=h(v,w) &&(k\in K_{y,\mathbb C})
\end{aligned}
$$
for all $`v,w\in U_y`$.

**Consequence.** [Finite dimensionality and splitting](../../../lean/AlgebraicFPP/IntegralUnitaryCommutant.lean#L24) follow from this assertion. For every inclusion $`i:V\hookrightarrow U_y`$ of submodules,
$$
 \dim_{\mathbb C}\mathrm{End}_{(\mathfrak l_y,K_y)}U_y<\infty,\qquad
 \exists r:U_y\to V\quad ri=1_V .
$$

**References.**

- A. W. Knapp and E. M. Stein, [*Intertwining operators for semisimple groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=66), Invent. Math. **60** (1980), 9–84, §§1 and 13, in particular Theorem 13.4.

**Lean.** [External assumption](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L29 "ClassicalFPP.SectionSix.External.unitary_induction") · [Statement](../../../lean/AlgebraicFPP/IntegralDiscreteFlags.lean#L76) · [Printed type](../../../lean/verification/axiom-statements.txt#L3) · [Justification](Justification.md#unitary-induction-on-a-face)

## V. The general linear groups

### 12. The full Levi correspondence

**Statement.** Let $`B`$ be a nondegenerate invariant Hermitian form on $`V`$.
For an irreducible $`K`$-type $`\tau`$ fix an invariant positive definite form $`p_\tau`$.
Define $`m_\tau`$ and its negative index by
$$
\begin{aligned}
 M_\tau(V)&=\mathrm{Hom}_K(\tau,V),\\
 B(fv,gw)&=m_\tau(f,g)\,p_\tau(v,w)
 &&(f,g\in M_\tau(V),\ v,w\in\tau),\\
 q_\tau(V,B)&=\max\{\dim E:E\subseteq M_\tau(V),\ m_\tau|_E<0\}.
\end{aligned}
$$

**The comparison in 12(a)–(c).** Let $`V`$ have lowest type $`\delta`$ and let $`(Y,H)`$ be its irreducible Hermitian
full Levi correspondent in [Vogan, Theorem 6.19](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20).
Write $`d_i`$ for the degrees and $`u_i`$ for the real exponents in the relevant case below. Put
$$
 I_k=\{i:d_i=k\},\qquad n_k=|I_k|,\qquad
 \nu^{(k)}=(u_i:i\in I_k)^\downarrow .
$$
The arrow denotes weakly decreasing rearrangement with multiplicities. For each $`n_k>0`$, let $`G_k`$ be the factor below and $`K_k`$ its maximal compact subgroup.
After removal of a character $`\chi_k`$ there is a simple spherical factor $`J_k`$ of exponents $`\nu^{(k)}`$
with nondegenerate invariant Hermitian form $`H_k`$ and
$$
 v_k\in J_k^{K_k},\qquad H_k(v_k,v_k)>0.
$$
The [symmetry of the exponents](../../../lean/AlgebraicFPP/SphericalBlockReversal.lean#L27) gives
$`\nu^{(k)}_i=-\nu^{(k)}_{n_k+1-i}`$.

If $`n_k\ge2`$, let $`\tau_k`$ be the compact type on this factor with highest weight
$$
 \begin{array}{c|c}
 \text{factor}&\mathrm{hw}(\tau_k)\\ \hline
 \mathrm{GL}(n_k,\mathbb C)&(1,0^{n_k-2},-1)\\
 \mathrm{GL}(n_k,\mathbb R)&(2,0^{n_k-1})\\
 \mathrm{GL}(n_k,\mathbb H)&(1,1,0^{n_k-2}).
 \end{array}
$$
Let $`K_L`$ be the compact subgroup of the full Levi. For $`n_k\ge2`$ there are a projection
$`p_k:K_L\twoheadrightarrow K_k`$, a $`K_L`$-module $`W_k`$, a sesquilinear form $`D_k`$ on $`W_k`$ and
a [linear isomorphism](../../../lean/AlgebraicFPP/VoganFullLevi.lean#L74) $`T_k:J_k\otimes W_k\longrightarrow Y`$.
For some $`w_k\in W_k`$, character $`\psi_k`$ of $`K_L`$, and $`a_k>0`$, one has
$$
\begin{aligned}
 g w_k&=\psi_k(g)w_k,\qquad \mathrm{Re}\,D_k(w_k,w_k)>0,\\
 g T_k(v\otimes w)&=\chi_k(p_k g)\, T_k((p_k g)v\otimes gw),\\
 H(T_k(v\otimes w),T_k(v\otimes w))&=a_k H_k(v,v)\,\mathrm{Re}\,D_k(w,w),\\
 \omega_k(g)&=\chi_k(p_k g)\psi_k(g)\,\tau_k(p_k g)
\end{aligned}
$$
for every $`g\in K_L`$, $`v\in J_k`$, $`w\in W_k`$.
Let $`\sigma_k`$ have the ambient label given below. For every nondegenerate invariant $`B`$ on $`V`$,
the [full Levi comparison](../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L43) is
$$
 \bigl(\exists v\in V(\delta),\ B(v,v)>0\bigr)
 \quad\Longrightarrow\quad q_{\sigma_k}(V,B)\ge q_{\omega_k}(Y,H).
$$
**Consequence.** The [tensor product inequality](../../../lean/AlgebraicFPP/VoganSphericalBlock.lean#L71) gives, under the same positivity hypothesis,
$$
 q_{\sigma_k}(V,B)\ge q_{\omega_k}(Y,H)\ge q_{\tau_k}(J_k,H_k).
$$

**Weights and parameters in 12(a)–(b).** Let $`X`$ be a simple Hermitian module for the special linear group
with dominant real infinitesimal character and no proper weakly good realization.
Take a lowest weight $`\mu`$ as below. Extend trivially over the positive scalars.
In each case a single list $`(u_i)`$ gives both the spherical factors above and the shifted character $`\xi`$ below.
Coordinates of $`\xi`$ are given up to a common translate and permutations within equal grading eigenspaces.

Let $`\mathfrak q=\mathfrak l+\mathfrak u`$ be the parabolic of the grading below and put $`S=\dim(\mathfrak u\cap\mathfrak k)`$.
For nonzero grading the [inducing assertion](../../../lean/AlgebraicFPP/AngularInducingParameter.lean#L28)
is the existence of a simple Levi module $`Z`$ with
$$
 \chi_Z=\chi_{\xi-\rho(\mathfrak u)},\qquad
 [Z:V_{\mu-2\rho(\mathfrak u\cap\mathfrak p)}]_{K\cap L}>0,\qquad
 X\preccurlyeq\mathcal R^S_{\mathfrak q}(Z).
$$
Here $`\rho`$ denotes a half-sum of roots and $`\preccurlyeq`$ denotes an irreducible subquotient.
For zero grading the assertion is $`\chi_X=\chi_\xi`$.

For any partition $`\mu`$ append zeros and put $`c_j=c_j(\mu)=\#\{i:\mu_i\ge j\}`$.
Let $`e_i`$ denote the $`i`$-th coordinate vector. For a complex factor in either case the ambient label is
$$
 \mathrm{hw}(\sigma_k)=\mu+e_{c_{k+1}+1}-e_{c_k}\qquad(n_k\ge2).
$$

**(a) Real group.** Let $`G=\mathrm{GL}(N,\mathbb R)`$, $`K=\mathrm O(N)`$, $`N\ge3`$,
and take $`X`$ for $`\mathrm{SL}(N,\mathbb R)`$. Write $`G^+=\{g:\det g>0\}`$.
For an admissible partition $`\mu`$ let $`E_\mu`$ be its $`K`$-type. The [orthogonal conventions](../../../lean/ClassicalFPP/SectionNineOrthogonal.lean#L47) are
$$
\begin{aligned}
 c_1+c_2&\le N,\qquad
 c_j(\mu^\ast)=\begin{cases}N-c_1&j=1,\\ c_j&j\ge2,\end{cases}\\
 E_{\mu^\ast}&\simeq E_\mu\otimes\det,\qquad
 \mathrm{Hom}_K(E_\lambda,E_\mu)=0\quad(\lambda\ne\mu),\\
 [E_\mu\otimes\mathrm{Sym}^2(\mathbb C^N):E_\lambda]_K&>0
 \qquad\text{under the two-box condition below.}
\end{aligned}
$$
For distinct admissible $`\mu,\lambda`$ the [two-box condition](../../../lean/ClassicalFPP/SectionNineRows.lean#L30)
requires a partition $`\beta`$ such that
$$
\begin{gathered}
 \mu_i\ge\beta_i\ge\mu_{i+1},\quad
 \lambda_i\ge\beta_i\ge\lambda_{i+1},\quad
 |\mu|+|\lambda|-2|\beta|=2,\\
 c_1+c_2=N,\quad (c_1(\lambda),c_2(\lambda))=(c_1,c_2)\\
 \Longrightarrow\quad c_1(\beta)=c_1,\quad \beta_{c_1}\in\{\mu_{c_1},\lambda_{c_1}\}.
\end{gathered}
$$

For every admissible $`\mu`$ with $`c_1\le m=\lfloor N/2\rfloor`$, the restriction of $`E_\mu`$ to $`\mathrm{SO}(N)`$
contains a [highest vector](../../../lean/AlgebraicFPP/OrthogonalDefiningExtension.lean#L62) of weight
$`\mu^+=(\mu_1,\ldots,\mu_m)`$. In dimension $`2m`$, choose isotropic vectors $`e_i^\pm`$ on the $`m`$ coordinate planes.
The [last-plane reflection](../../../lean/AlgebraicFPP/OrthogonalDefiningExtension.lean#L49) acts on the defining representation by
$$
 r e_i^\pm=e_i^\pm\quad(i<m),\qquad r e_m^\pm=e_m^\mp .
$$
In odd dimension take $`r`$ to be an orthogonal reflection.

Suppose $`V_{\mu^+}`$ is a lowest $`\mathrm{SO}(N)`$-type of $`X`$.
Let $`V`$ be simple for $`G`$, with $`[V:E_\mu]_K>0`$ and a nondegenerate invariant Hermitian form.
Suppose that for some $`G^+`$-intertwiner $`f:V|_{G^+}\to X`$ one of the two maps
$$
\begin{aligned}
 f&:V|_{G^+}\longrightarrow X,\\
 f_r&:V|_{G^+}\longrightarrow X\oplus X^r,\qquad f_r(v)=\bigl(f(v),f(rv)\bigr)
\end{aligned}
$$
is bijective. Here $`X^r`$ is obtained by conjugating the action by $`r`$.
Let $`\mathcal S(\mathcal D)`$ denote the standard modules with parameter multiset $`\mathcal D`$ and trivial positive scalar action.
There exist $`u_i\in\mathbb R`$ for $`1\le i\le N-c_2`$ such that, with $`d_i=\mu_i`$,
$$
\begin{aligned}
 \mathcal D&=\{(d_i,u_i):1\le i\le N-c_2\}_{\mathrm{mult}},\\
 &\exists S\in\mathcal S(\mathcal D),\quad S\twoheadrightarrow V,\\
 \xi&\sim\bigsqcup_{d_i\le1}\{u_i\}
 \ \sqcup\!
 \bigsqcup_{d_i\ge2}
 \left\{\frac{u_i+d_i-1}{2},\frac{u_i-d_i+1}{2}\right\}.
\end{aligned}
$$
The grading on a real line is zero. On plane $`i`$ it is $`\pm(d_i-1)/2`$.
The factor of degree $`k`$ is real for $`k=0,1`$ and complex for $`k\ge2`$.
For $`\mu=(\gamma,1^b)`$ with all parts of $`\gamma`$ at least two put $`S(\mu)=(\gamma,2,1^b)`$.
The two real [ambient labels](../../../lean/AlgebraicFPP/VoganSelectedRow.lean#L30) in the comparison for $`\delta=E_\mu`$ are
$$
 \sigma_0=E_{S(\mu)},\qquad \sigma_1=E_{S(\mu^\ast)^\ast}
 \qquad\text{whenever }n_0\ge2,\ n_1\ge2\text{ respectively}.
$$

**Uniqueness and plane induction.** A line $`(d,u)`$ has character $`\mathrm{sgn}^d|\cdot|^u`$ for $`d=0,1`$.
Write $`\epsilon(g)=\mathrm{sgn}(\det g)`$ and let $`\iota`$ act entrywise on parameters by
$$
 \iota(d,u)=
 \begin{cases}
 (1-d,u)& d=0,1,\\
 (d,u)& d\ge2 .
 \end{cases}
 \qquad
 \mathcal S^\pm(\mathcal D)=\mathcal S(\mathcal D)\cup
 \{\epsilon\otimes S:S\in\mathcal S(\iota\mathcal D)\}.
$$
For $`S_i\in\mathcal S^\pm(\mathcal D_i)`$ and a simple $`V'`$ the [uniqueness assertion](../../../lean/AlgebraicFPP/RealStandardParameters.lean#L33) is
$$
 \bigl(S_1\twoheadrightarrow V'\ \text{and}\ S_2\twoheadrightarrow V'\bigr)
 \quad\Longrightarrow\quad \mathcal D_1=\mathcal D_2 .
$$
If $`N=2m`$, $`\ell_i\ge1`$ and $`v_i\in\mathbb R`$, put
$$
 \mathcal D(\ell,v)=
 \bigsqcup_{i=1}^{m}\{(\ell_i,v_i)\}
 \ \sqcup\bigsqcup_{\ell_i=1}\{(0,v_i)\}.
$$
For each $`S\in\mathcal S(\mathcal D(\ell,v))`$, one has $`\sum_i v_i=0`$ and there is a
[full plane realization](../../../lean/AlgebraicFPP/RealPlaneInduction.lean#L75) for a flag $`P`$ with Levi $`\mathrm{GL}(2,\mathbb R)^m`$,
$$
\begin{aligned}
 S&\simeq I_P^G(D_{\ell_1}\boxtimes\cdots\boxtimes D_{\ell_m},\lambda_v),\\
 d\lambda_v(B_1,\ldots,B_m)&=\sum_i v_i\,\mathrm{tr}\,B_i,\\
 D_\ell|_{\mathrm{SO}(2)}&\simeq
 \bigoplus_{s\ge0}(\mathbb C_{\ell+2s}\oplus\mathbb C_{-\ell-2s}).
\end{aligned}
$$
Here $`\mathbb C_t`$ is the circle character $`z\mapsto z^t`$. Both limit strings occur at $`\ell=1`$.
[Restriction to $`G^+`$](../../../lean/AlgebraicFPP/RealPlaneInduction.lean#L91) is proved separately.

**(b) Quaternionic group.** Let $`X`$ be as above for $`\mathrm{SU}^*(2n)`$, $`n\ge1`$, with lowest $`\mathrm{Sp}(n)`$-type $`\delta`$ of highest weight
$`\mu_1\ge\cdots\ge\mu_n\ge0`$. Extend $`X`$ trivially on the central factor of $`\mathrm{GL}(n,\mathbb H)`$,
$$
 \mathrm{GL}(n,\mathbb H)=\mathbb R_{>0}I_n\times\mathrm{SU}^*(2n),\qquad
 V|_{\mathrm{Sp}(n)}=X|_{\mathrm{Sp}(n)},\qquad dV(I_n)=0.
$$
There exist $`u_1,\ldots,u_n\in\mathbb R`$ such that $`d_i=\mu_i`$ and the [shifted character and grading](../../../lean/AlgebraicFPP/QuaternionicLists.lean#L13)
are given by
$$
\begin{aligned}
 \xi&\sim\bigsqcup_{i=1}^{n}
 \left\{\frac{u_i+\mu_i+1}{2},\frac{u_i-\mu_i-1}{2}\right\},\\
 (h_i^+,h_i^-)&=
 \begin{cases}
 ((\mu_i+1)/2,-(\mu_i+1)/2)&\mu_i>0,\\
 (0,0)&\mu_i=0.
 \end{cases}
\end{aligned}
$$
In particular the two entries for $`\mu_i=0`$ are $`u_i/2\pm1/2`$.
For every $`n_k>0`$ the corresponding group and, if $`n_k\ge2`$, the [ambient highest weight](../../../lean/AlgebraicFPP/VoganSelectedRow.lean#L74) are
$$
\begin{aligned}
 G_k&=\begin{cases}
 \mathrm{GL}(n_0,\mathbb H)&k=0,\\
 \mathrm{GL}(n_k,\mathbb C)&k>0,
 \end{cases}\\
 \mathrm{hw}(\sigma_k)&=\begin{cases}
 \mu+e_{c_1+1}+e_{c_1+2}&k=0,\\
 \mu+e_{c_{k+1}+1}-e_{c_k}&k>0 .
 \end{cases}
\end{aligned}
$$
The full Levi comparison holds for this $`V,\delta`$ and these $`\sigma_k`$ with the same list $`(u_i)`$ as in $`\xi`$.

**(c) Real dimension two.** Let $`G=\mathrm{GL}(2,\mathbb R)/\mathbb R_{>0}`$ and $`K=\mathrm O(2)`$.
For admissible $`\mu=(\mu_1,\mu_2)`$ put $`k=\mu_1-\mu_2`$.
In an isotropic basis write $`t_z=\mathrm{diag}(z,z^{-1})`$ and let $`r`$ interchange the two basis vectors.
For $`z\in\mathbb C^\times`$ the [character of $`E_\mu`$](../../../lean/AlgebraicFPP/RealTwoCoordinates.lean#L81) satisfies
$$
 \bigl(\chi_\mu(t_z),\chi_\mu(t_z r)\bigr)=
 \begin{cases}
 (1,(-1)^{\mu_2})&k=0,\\
 (z^k+z^{-k},0)&k>0 .
 \end{cases}
$$
Let $`X`$ be simple with real infinitesimal character and a nondegenerate invariant Hermitian form. Assume
$$
 [X:E_\mu]_K>0,\qquad k=\min_{[X:E_\lambda]_K>0}(\lambda_1-\lambda_2).
$$
The determinant and two-box assertions of 12(a) hold for $`N=2`$. There are two alternatives.

1. **$`k=0,1`$.** There are [two line parameters](../../../lean/AlgebraicFPP/RealTwoData.lean#L41)
$`(\mu_1,u_1),(\mu_2,u_2)`$ with
$$
 \xi\sim(u_1,u_2),\qquad \chi_X=\chi_\xi,\qquad
 \mu_1=\mu_2=\epsilon\ \Longrightarrow\,
 q_{\sigma_\epsilon}(X,B)\ge q_{\omega_\epsilon}(Y,H)
$$
under the preceding normalization. The full Levi factors have the degrees $`\mu_i`$.
For $`k=1`$ each parity occurs once.

2. **$`k\ge2`$.** There exist a [proper $`\theta`$-stable parabolic](../../../lean/AlgebraicFPP/RealTwoInduction.lean#L55)
$`\mathfrak q=\mathfrak l+\mathfrak u`$ and a Levi module $`Z`$ of infinitesimal character $`\lambda`$ with
$$
\begin{aligned}
 \dim Z&=1,\qquad \dim(\mathfrak u\cap\mathfrak k)=0,\qquad
 \langle\lambda,\alpha^\vee\rangle=k-2
 \quad(\alpha\in\Delta(\mathfrak u)),\\
 X&\preccurlyeq\mathcal L^{\mathfrak q}_0(Z),\qquad
 \mathcal L^{\mathfrak q}_0(Z)\ \text{irreducible}.
\end{aligned}
$$
Here $`\mathcal L^{\mathfrak q}_0`$ denotes left cohomological induction in degree zero.

**References.**

- D. A. Vogan, Jr., [*The unitary dual of GL(n) over an archimedean field*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=11), Invent. Math. **83** (1986), 449–505. For (a) and (b) see §§5–6, (5.18)–(5.31), [Theorem 6.19](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20), [Lemma 7.4, Definition 7.6, Lemmas 8.8 and 9.1, Definition 9.3, Corollary 9.4 and Proposition 10.2(a)–(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=22), pp. 470–475.
- (c) Vogan, [Definition 3.7, p. 454](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=6), [Proposition 5.17 and (5.18)–(5.23), pp. 461–462](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=13), [Lemma 6.9, Definition 6.11 and (6.12), pp. 465–466](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=17), [Theorems 6.18(b) and 6.19(a)–(b), pp. 468–469](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=20), [Corollary 9.4 and Proposition 10.2(a)–(b), pp. 474–475](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=26).
- (a), (c) S. Okada, [*Pieri rules for classical groups and equinumeration between generalized oscillating tableaux and semistandard tableaux*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i4p43/pdf#page=10), Electron. J. Combin. **23** (2016), Paper 4.43, Theorem 3.2(2) and Corollary 3.3. For (a) see also Corollary 3.4 and Remark 3.5.
- (a) J. D. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary representations of real reductive groups*](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [Astérisque **417** (2020)](https://smf.emath.fr/sites/default/files/2020-09/smf_ast_417__sample.pdf), [Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=29), [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=31) and [Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf#page=33).

**Lean.** [Assumption (a) – Real group](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L21 "ClassicalFPP.SectionNine.External.real_correspondence") · [Statement](../../../lean/AlgebraicFPP/VoganOrthogonalSpectrum.lean#L32) · [Printed type](../../../lean/verification/axiom-statements.txt#L16) · [Justification](Justification.md#the-full-real-group)

[Assumption (b) – Quaternionic group](../../../lean/AlgebraicFPP/GeneralLinearReferences.lean#L26 "ClassicalFPP.SectionNine.External.quaternionic_correspondence") · [Statement](../../../lean/AlgebraicFPP/VoganQuaternionicSpectrum.lean#L27) · [Printed type](../../../lean/verification/axiom-statements.txt#L17) · [Justification](Justification.md#the-quaternionic-group)

[Assumption (c) – Real dimension two](../../../lean/AlgebraicFPP/RealTwoProposition.lean#L50 "ClassicalFPP.ABPTV.External.real_two_correspondence") · [Statement](../../../lean/AlgebraicFPP/RealTwoData.lean#L54) · [Printed type](../../../lean/verification/axiom-statements.txt#L32) · [Justification](Justification.md#the-real-group-in-dimension-two)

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
For each positive flag $`y`$ with distinct entries and $`x_i<x_j\Rightarrow y_i<y_j`$, write $`P_y=M A N_y`$.
[SplitOrdinaryCorrespondence](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L29) requires an irreducible $`Z`$ with
$$
 dZ=0,\qquad \mathrm{Hom}_{K\cap M}(Z,\mu|_{K\cap M})\ne0,\qquad
 X\preccurlyeq I_{P_y}^G(Z,x).
$$

**Fine lines.** For each [fine restriction](../../../lean/AlgebraicFPP/PrincipalFineType.lean#L33) $`Z`$ of dimension one,
[FinePrincipalIntegrals](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L66) requires the
[normalized comparisons for the flags and their restrictions on each face](../../../lean/AlgebraicFPP/PrincipalFactors.lean#L47).
These include the conditions on the zero induction $`U_0`$,
$$
 \dim_{\mathbb C}\mathrm{End}(U_0)<\infty,\qquad
 \forall i:V\hookrightarrow U_0,\quad\exists r:U_0\to V,\quad ri=1_V ,
$$
and the image and equivalence assertions for the chosen simple summands.
