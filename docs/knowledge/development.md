# Order of proof

## The first noncompact level

Fix a lowest $K$-type $\mu$ of the irreducible Hermitian module $X$. Definition 2.1 includes the full isotypic spaces of all lowest types and of the constituents of their tensor products with $\mathfrak p$. Orthogonality and nondegeneracy on these spaces justify Hypothesis 2.2 in a proof by contradiction. The existing definition and the two-sign criterion apply as soon as the algebraic compact data have been identified. [Preliminaries](paper/02.md) · [First-level criterion](nodes/ClassicalFPP.Foundations/first_level_core.md)

## Cohomological induction

Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic and let $M\subset K$ be the complexified compact Levi and maximal compact groups. Write $P_M^K$ and $\Gamma_M^K$ for the left and right adjoints of restriction from algebraic $(\mathfrak g,K)$-modules to $(\mathfrak g,M)$-modules. For an algebraic $(\mathfrak l,M)$-module $Z$ put $Z^\#=Z\otimes\det\mathfrak u$ and $C=\operatorname{Coind}_{(\mathfrak q,M)}^{(\mathfrak g,M)} Z^\#$.

**Existence and independence.** The module $C$ admits an injective resolution in $(\mathfrak g,M)$. For any two such resolutions $C\to I^\bullet$ and $C\to J^\bullet$ and every $n\ge0$,
$$
\mathcal R^n_{\mathfrak q}(Z)=H^n(\Gamma_M^K I^\bullet)
\cong_{(\mathfrak g,K)}H^n(\Gamma_M^K J^\bullet).
$$
The same comparison holds for resolutions of isomorphic $(\mathfrak g,M)$-modules. [Existence theorem](nodes/ClassicalFPP.Foundations/algebraic_injective_resolutions.md) · [Independence theorem](nodes/ClassicalFPP.Foundations/zuckerman_resolution_independence.md)

**Middle-degree comparison.** For $H=K,M$ assume that complex points separate $\mathcal O(H)$ and that $\mathcal O(H)$ is a direct sum of finite-dimensional subcoalgebras with $\mathbb C\,1$ as a summand. Set $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$ and fix $\varepsilon:\det(\mathfrak k/\mathfrak m)^*\xrightarrow{\sim}\mathbb C$, where $\mathfrak m=\operatorname{Lie}(M)$. There is a natural isomorphism of functors with values in algebraic $(\mathfrak g,K)$-modules
$$
E^\varepsilon:L_S P_M^K\xrightarrow{\ \sim\ }R^S\Gamma_M^K .
$$
Its restriction to $(\mathfrak k,K)$ is the compact relative duality isomorphism. [Bernstein–Zuckerman comparison](nodes/ClassicalFPP.Foundations/bernstein_zuckerman_compact_multiplicity.md)

**Hermitian duality and the bottom layer.** For any algebraic Levi module $Z$ put $X=\mathcal R^S_{\mathfrak q}(Z)$ and $W=U(\mathfrak k)\otimes_{U(\overline{\mathfrak q}\cap\mathfrak k)}Z^\#$, where $\overline{\mathfrak q}$ is the opposite parabolic. Under point separation for both compact groups the compact Zuckerman functor gives
$$
\beta_Z:R^S\Gamma_{\mathfrak k,M}^K(W)\longrightarrow X|_{\mathfrak k}.
$$
Under the coalgebra hypotheses above, assume also that the adjoint action is defined over the real form. If $Z$ is irreducible and weakly good with finite $M$-multiplicities and a nondegenerate invariant Hermitian form, then $X\cong_{(\mathfrak g,K)}X^h$, where $X^h$ is its rational Hermitian dual. [Theorem 2.3](paper/02.md#result-2-3) gives both signature inequalities on the image of $\beta_Z$ in the selected quotient. [Hermitian comparison and bottom-layer map](nodes/ClassicalFPP.Foundations/normalized_hermitian_factorization.md)

**Rational determinant cancellation.** Put $N=\overline{\mathfrak u}\cap\mathfrak k$ and $V=\mathfrak u\cap\mathfrak p$. The actual compact Levi coactions give $\det\mathfrak u\otimes\det N\simeq\det V$ and $\det N\otimes Z^\#\simeq\det V\otimes Z$, including $S=0$. Compatible positive-line coordinates now give invariant Hermitian coefficient forms for which the actual rational coefficient comparison is an isometry. Positivity of either coefficient form is equivalent to positivity of the inducing form. The weight of the last determinant is the compact shift for the selected lowest types. Induction in stages requires a separate comparison. [Compact multiplicities and determinant comparison](nodes/ClassicalFPP.Foundations/bernstein_compact_shapiro.md)

## The selected quotient

Use Lemma 3.10 to select the irreducible tempered summand containing the prescribed multiplicity-one type $U$. At an equality of exponents, verify Lemma 3.11 on both $U$ and the detecting type $\tau$. The Langlands image theorem identifies the image with the independently defined quotient $J(v)$. For the factorization $A(v)=C(v)B$, injectivity on the relevant local types gives $[J(v):\tau]=\operatorname{rank}B_\tau$. A polynomial Gram matrix on a local basis of the quotient then gives constant inertia. A nonzero moving projection gives a strictly negative leading coefficient. The bottom-layer map and the ambient tensor occurrence in (3.3) complete Theorem 3.12. [Common framework](paper/03.md#result-3-12) · [Assumed intertwining theorems](paper/admissions.md)

## The classical families

| Section | Reduction | Remaining decisive calculation |
| --- | --- | --- |
| [4](paper/04.md) | Split symplectic residual sign or trivial lines | At the split junction retain ties and zero. Prove detection and injectivity on the local types of each plateau datum. |
| [5](paper/05.md) | Quaternionic symplectic residual lines | Orient exponents before selecting moving lines. Include compact-weight-zero lines in the spectral coordinates and check the quaternionic end constants. |
| [6](paper/06.md) | Integral orthogonal data | Treat ordinary and terminal violations, identify the residual discrete planes and lines, and check the actual ambient witness. |
| [7](paper/07.md) | Genuine spin data | Identify the Clifford action with the normalized end operator. Preserve the selected orientation and tempered character, including at equal exponents and along the odd split ray. |
| [8](paper/08.md) | Quaternionic orthogonal residual determinant character | Use the admissible sign of the exterior-square shift, the area-form exchanges, and the bound on each local end. |
| [9](paper/09.md) | Real and quaternionic general linear transfer | Fix the spherical deformation and normalized long operator. For even real dimension identify the detected type in the required index-two summand. |

Apply the quoted $U(p,q)$ theorem after scalar extension in the special unitary case. Apply the cited Dong–Wong result in the complex case. A compact simple group has a proper good-range Cartan realization. Lemma 10.1 then gives Theorem 1.1 for every connected linear form. Corollary 10.2 uses the theorem on a violating factor and tensors its two witnesses with the same nonisotropic vectors. [Assembly](paper/10.md) · [Theorem 1.1](paper/01.md)

## Extent of the algebraic prerequisites

For each classical family, use the compact actions and normalized intertwiners on the fibers specified in its proof. The required comparisons are those on the lowest and detecting compact types. [Order of the remaining proofs](reuse.md) · [Supporting results](foundations.md)

**Selection and normalization.** For the compact weight $\mu$ and the chosen parabolic, the Levi weight is $\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)$. The selected constituent is a quotient $q\colon U\to X$ of a submodule $i\colon U\to R^S_{\mathfrak q}(Z)$. The relevant compact image is $I=q(i^{-1}(\operatorname{im}\beta_Z))$. Given an invariant nondegenerate Hermitian form $h$ on $X$, the Levi form $b$ can be chosen so that for every corresponding pair of isotypic spaces $V,W$ the injection $V\hookrightarrow W\cap I$ is isometric. This gives
$$
\operatorname{in}(b,V)\leq\operatorname{in}(h,W\cap I)\leq\operatorname{in}(h,W)
$$
for the ordered pairs of positive and negative indices. See [Signature on the selected bottom layer](nodes/ClassicalFPP.Foundations/bottom.md) and [Theorem 2.3](paper/02.md#result-2-3).

The conclusions about a selected simple subquotient do not by themselves imply irreducibility or unitarity of the entire induced object in a prescribed range. For the applications of Lemmas 3.4 and 3.5, irreducibility in the good range remains a separate hypothesis.
