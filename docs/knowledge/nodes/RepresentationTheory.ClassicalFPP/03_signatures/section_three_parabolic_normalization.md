---
id: classical_fpp.section_three_parabolic_normalization
title: Nilradical weights and the normalized compact action
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_three_modular_normalization
- classical_fpp.parameter_affine
- classical_fpp.compact_section_evaluation
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 16, Lemma 3.6
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeModularDirections
  - ClassicalFPP.SectionThreeNilradicalNormalization
  - ClassicalFPP.SectionThreeParabolicNormalization
  declarations:
  - ClassicalFPP.NormalizedParabolic.lieCharacter_eq_zero_on_bracketSpan
  - ClassicalFPP.NormalizedParabolic.lieCharacter_eq_zero_on_weight_basis_image
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_compact_eq_zero
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_Levi_eq_zero
  - ClassicalFPP.NormalizedParabolic.determinant_eq_exp_sum_of_weight_basis
  - ClassicalFPP.NormalizedParabolic.exists_nilradical_conjugation_haarFactor
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_split_nilradical_weights
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_parabolic_decomposition
  - ClassicalFPP.NormalizedParabolic.normalized_inducing_apply_of_nilradical_weights
  - ClassicalFPP.NormalizedParabolic.compact_picture_evaluation_of_nilradical_weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Theorem.** Let $P$ be a finite-dimensional real Lie group admitting a smooth linear representation with injective differential. Suppose $P=N\rtimes L$, where $N$ is the group of real points of a smooth affine unipotent algebraic group. The specified inclusions of $N$ and $L$ give a homeomorphism $N\times L\to P$ by multiplication, and the conjugation automorphisms of $N$ and their inverses are smooth. Write $\mathfrak r=\mathrm{Lie}(P)$ and $\mathfrak n=\mathrm{Lie}(N)$, identifying $\mathfrak n$ with its image in $\mathfrak r$. Let $\delta_P$ be the Haar modular character and put $\kappa=\delta_P^{1/2}$, using the positive square root.

Let $X_a\in\mathfrak r$ satisfy $\exp_P X_a\in Z(L)$. Fix a real basis $(n_i)_{i\in I}$ of $\mathfrak n$ and real numbers $\lambda_i$ such that
```math
[X_a,n_i]=\lambda_i n_i\qquad(i\in I).
```
Then
```math
d\kappa(X_a)=\frac12\sum_{i\in I}\lambda_i.
```

Suppose, in addition, that $\mathfrak m\subseteq\mathfrak r$ is a Lie subalgebra, that $j:C\to P$ is a smooth homomorphism from a compact Lie group, and that
```math
\mathfrak m\subseteq dj(\mathrm{Lie}\,C)+[\mathfrak m,\mathfrak m].
```
Suppose there exist $H\in\mathfrak r$ and nonzero real numbers $\gamma_i$ with $[H,n_i]=\gamma_i n_i$. For every $Y_m\in\mathfrak m$ and $Y_n\in\mathfrak n$,
```math
d\kappa(Y_m+X_a+Y_n)=\frac12\sum_{i\in I}\lambda_i.
```
If the basis consists of restricted-root vectors, then each restricted root occurs in this sum according to the dimension of its root space. Thus the sum is $\rho_P(X_a)$, where $\rho_P$ is the half-sum of the nilradical restricted roots, with multiplicities.

**Proof.** The differential of conjugation by $\exp_P X_a$ acts on $n_i$ by $e^{\lambda_i}$. Its determinant on $\mathfrak n$ is therefore $\exp(\sum_i\lambda_i)$. For a smooth automorphism of a real unipotent group, the factor by which Haar measure changes is the absolute determinant of its differential. The modular character of a Levi section is this factor multiplied by the modular character of the corresponding Levi element. A central Levi element has modular character one. Hence
```math
\delta_P(\exp_P X_a)=\exp\left(\sum_i\lambda_i\right).
```
The half-modular character is positive, so its differential is real. Evaluating the character on the one-parameter subgroup gives $2d\kappa(X_a)=\sum_i\lambda_i$.

The scalar Lie algebra character $d\kappa$ vanishes on brackets. Thus
```math
0=d\kappa([H,n_i])=\gamma_i d\kappa(n_i),
```
and $d\kappa$ vanishes on $\mathfrak n$. The half-modular character is trivial on every compact group image. Consequently its differential vanishes on $dj(\mathrm{Lie}\,C)$ and on $[\mathfrak m,\mathfrak m]$, hence on $\mathfrak m$. Additivity proves the second equality. $\square$

**Theorem.** In normalized parabolic induction, use the actual half-modular character, the specified Levi retraction, and the logarithmic split homomorphism. Let $Y=Y_m+Y_a+Z-\theta Z$ be the prescribed tangent decomposition, put $W_Y=Z+\theta Z$, and write a compact vector as $w(k)=\phi(k^{-1}w)$. With the nilradical weight basis and Levi conditions of the preceding theorem, the inducing differential and the compact action have the formulas
```math
d\delta_\nu(Y_m+Y_a+2Z)=\sigma(Y_m)+(\nu+\rho_P)(Y_a),
```
```math
\pi_\nu(Y)w(1)=-\phi(W_Yw)+\sigma(Y_m)\phi(w)+(\nu+\rho_P)(Y_a)\phi(w).
```
The same identity determines the full compact section by covariance. If $T_\Psi(\zeta)(k)=\Psi(k^{-1}\zeta)$ and $P_\tau$ is the full $\tau$-isotypic projection, then
```math
P_\tau T_\Psi=T_\Psi P_\tau,\qquad
P_\tau T_\Psi\ne0\ \Longleftrightarrow\ \Psi P_\tau\ne0.
```

**Proof.** Differentiation of $\kappa\exp(\nu\log A)$ gives $d\kappa+\nu\,d\log A$. The preceding theorem identifies the first summand with $\rho_P$ on the split component and proves that the other parabolic directions contribute zero. The normalized inducing action adds the Levi differential. Subtracting the compact differential gives the displayed evaluation formula. Covariance reconstructs the section from its evaluation at the identity. Equivariance commutes with the full isotypic projections, and the section is zero precisely when its defining evaluation map is zero. $\square$

**Scope.** The product decomposition, conjugation maps, tangent inclusions, restricted-root basis and Levi directions are specified as geometric data of the parabolic. The Haar modular identity, its half-sum differential and the normalized compact formula are proved from those data. No split Cartan subalgebra of the whole real Lie algebra and no one-dimensionality of restricted-root spaces are assumed. No modular determinant formula is supplied as an independent hypothesis.
