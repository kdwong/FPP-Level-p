---
id: classical_fpp.section_three_normalized_deformation
title: Deformation and transfer from specified normalized compact data
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.parameter_affine
- classical_fpp.deformation_negative_witness
- classical_fpp.section_three_selected_image
- classical_fpp.section_three_local_factors
- classical_fpp.section_three_tensor_transfer
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Section 3, Theorem 3.12
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeNormalizedDeformation
  - ClassicalFPP.SectionThreeCompactDirection
  - ClassicalFPP.SectionThreeCentralFactor
  - ClassicalFPP.SectionThreeLocalFactors
  - ClassicalFPP.SectionThreeTensorTransfer
  - ClassicalFPP.SelectedLowestTypeNormalization
  declarations:
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_transfer
  - ClassicalFPP.SectionThree.normalized_compact_deformation_witnesses
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_subspace_transfer
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_firstLevel_transfer
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_tensor_transfer
  - ClassicalFPP.SectionThree.exists_real_detecting_coefficient_of_compact_evaluation
  - ClassicalFPP.SectionThree.meromorphic_central_twist_operator_constant
  - ClassicalFPP.SectionThree.LocalBranchingFactorization.injective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Definition.** Let $C,K$ be groups, $i:C\to K$ a homomorphism and $E$ a complex representation of $C$. Compact coinduction consists of functions $f:K\to E$ satisfying $f(i(c)k)=c\cdot f(k)$; $K$ acts by right translation. Let $\mathcal V$ be a completely reducible $K$-submodule of this representation, equipped with a positive definite invariant Hermitian form
$$h_0(f,g)=\int_K b_E(f(k),g(k))\,d\nu_K(k).$$
Let $\mathfrak g_0$ be a real Lie algebra and put $\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0$. A specified compact deformation consists of enveloping-algebra actions $\rho_v$ on $\mathcal V$, for $v\ge0$, whose Lie actions satisfy
$$\rho_v(Y)=A(Y)+v\Delta(Y).$$
The moving action is compact covariant and has real scalar evaluation
$$\operatorname{ev}_1(\Delta(Y)f)=z(Y)\operatorname{ev}_1(f)\qquad(Y\in\mathfrak g_0),$$
where $z:\mathfrak g_0\to\mathbb R$. In normalized parabolic induction this identity follows from the actual inducing differential and the real split parameter displacement.

**Theorem.** Fix irreducible compact types $U,\tau$, with $[\mathcal V:U]=1$, and an embedding $j:U\to\mathcal V$. For every $v\ge0$, let $J(v)$ be an independently specified irreducible quotient of a stable submodule $N(v)\subseteq\mathcal V$ containing $\mathcal V[U]$. Let $q_v:N(v)\twoheadrightarrow J(v)$ preserve both actions. Suppose $J(v)$ contains $U$ and has a nondegenerate invariant Hermitian form $h_v$ positive on its lifted lowest isotypic space.

Assume that compact evaluation of $Y\otimes u\mapsto\Delta(Y)j(u)$ is nonzero on the full $\tau$-isotypic space, as in (D4). Let $A_v:\mathcal V\to W$ be specified compact long operators whose actual images are equivariantly isomorphic to $J(v)$. On the finite-dimensional $\tau$-multiplicity spaces, suppose
$$ (A_v)_\tau=C_vB_v(s_0). $$
Suppose $C_v$ has the specified finite factorization on the detecting multiplicities into local maps whose Frobenius diagrams and complete branching decompositions satisfy the preceding local-factor theorem. The coefficient maps are defined on subrepresentations containing the full contributing local isotypic spaces and are injective there.
Suppose $B_v(s)$ is meromorphic in $s$, regular at $s_0$, and has the common positive-parameter integral expression
$$ B_v(s)u=\int_\Omega
 \exp\bigl((\lambda+s\zeta+v\eta)(a(n))\bigr)\,k_u(n)\,d\nu_\Omega(n). $$
Here $a(n)$ lies in the image of a fixed complex linear map $d:H\to\mathfrak a_{\mathbb C}$, the functionals $\lambda,\zeta,\eta$ belong to $\mathfrak a_{\mathbb C}^*$, and $\eta d=0$. All other integral data are fixed.

Then $h_0^{J}=h_{v=0}$ has a positive vector on its lifted lowest-type space and a negative vector on $J(0)[\tau]$.

Let $X$ be any complex representation of a compact group, let $\mathfrak p$ be its specified tangent representation, and let $X_{\leq\mathfrak p}$ denote the sum of the lowest isotypic spaces and all isotypic spaces occurring in their tensor products with $\mathfrak p$. Lowest types are defined using the prescribed real costs; for real reductive groups these costs are the squared Vogan norms. If a linear bottom-layer comparison sends the prescribed lowest and detecting types into $X_{\leq\mathfrak p}$, with a common nonzero real factor in their diagonal forms, the ambient form is indefinite on $X_{\leq\mathfrak p}$. More generally, the same assertion holds with any specified subspace in place of $X_{\leq\mathfrak p}$.

The comparison may instead be given on $J(0)\otimes Z$. Suppose the spectator form $s$ is Hermitian and nondegenerate on a specified nonzero lowest-type subspace $Z_0\subseteq Z$, and the two bottom-layer comparisons have the common form $c(h_0^J\otimes s)$, with $c\in\mathbb R\setminus\{0\}$. Then the same indefiniteness conclusion holds.

**Proof.** The positive compact integral defines the reference inner product on $\mathcal V$. Compact covariance and real scalar evaluation make $\Delta(Y)$ symmetric for real $Y$. The nonzero compact evaluation gives real $Y$ and vectors $u\in\mathcal V[U]$, $w\in\mathcal V[\tau]$ with $h_0(w,\Delta(Y)u)\ne0$.

Multiplicity one and the selected quotient map give real scalars $r_v\ne0$ such that $\widetilde h_v=r_vh_v$ agrees with $h_0$ on $\mathcal V[U]$. Positivity on this space implies $r_v>0$. Thus normalization preserves both signs.

The central condition makes the displayed integrands independent of $v$. Meromorphic continuation gives $B_v(s_0)=B_0(s_0)$. The local branching theorem and the finite factorization imply that $C_v$ is injective, hence injective on $\operatorname{im}B_0(s_0)$. The actual long-operator image comparison therefore gives
$$\dim_{\mathbb C}J(v)[\tau]=\dim_{\mathbb C}V_\tau\,\operatorname{rank}B_0(s_0).$$
The polynomial Gram argument therefore keeps the negative index constant on the parameter ray. The nonzero symmetric moving coefficient gives a negative quadratic leading term for large $v$, hence a negative vector at $v=0$. Since $r_0>0$, that vector is also negative for the original form $h_0^{J}$. The lowest-type positivity supplies the other sign. These residual conclusions require no ambient Lie algebra.

A common nonzero real comparison factor either preserves or reverses both signs, so their images make the ambient form indefinite. The definition of the first level contains the indicated lowest and neighboring isotypic spaces. For the tensor comparison, nondegeneracy on $Z_0$ gives $w\in Z_0$ with $s(w,w)\ne0$. Hermiticity makes $s(w,w)$ real. Restricting the bottom-layer map to $x\mapsto x\otimes w$ gives the common nonzero real factor $c\,s(w,w)$, and the preceding argument applies. $\square$

**Scope.** The statement uses the actual compact long operators and their image representations. It derives the normalization, detecting coefficient, constant intermediate factor, complementary injectivity, residual witnesses and tensor comparison. The general first-level conclusion requires no semisimplicity assumption on an ambient Lie algebra; the Cartan-pair version is a corollary. The chosen parabolic family must still provide its induced realization, image comparison, local branching and the identifications with the chosen regular factor values. The comparison with cohomological induction is supplied externally; Theorem 2.3 is unchanged.
