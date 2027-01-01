# Citations by manuscript application

The [catalogue of assumptions](admissions.md) lists the Lean axioms and their [dependencies](dependence.md). The numbering below follows the manuscript application index used in the paper blueprint. It is independent of the numbering in the catalogue.

<details>
<summary>Results cited by manuscript application</summary>

The following references are arranged by their use in the manuscript. A theorem may enter an intermediate deduction as a hypothesis and be supplied later in the proof. The [statement catalogue](../../../MAIN_THEOREM_PRESERVATION.md) gives the precise implications established in Lean. The [final statements](../../../lean/verification/theorem-statements.txt#L358-L374) retain three hypotheses on genuine representations in addition to the eighteen external results used in the proofs.

The proof of [Theorem 2.3](02.md) uses the algebraic hypotheses in the [verification record](../../../lean/verification/README.md). It has no dependence on this list. In particular the good-range theorem is used separately to identify the entire induced object in range applications.

**1. The Hermitian criterion.** An irreducible module with real infinitesimal character is Hermitian if and only if it is isomorphic to its Cartan twist.

**Reference.** Davis–Mason-Brown, Lemma 2.4, cited on p. 5. **Direct applications.** [Theorem 2.4](02.md#L67), [Proposition 6.4](06.md#L46), [Lemma 7.1](07.md#L7), [Lemma 8.1](08.md#L11).

**2. Langlands image theorem.** For the selected irreducible tempered datum in standard order, the image of the normalized long standard intertwiner is isomorphic, as a Harish–Chandra module, to the independently defined irreducible Langlands quotient. Equal real exponents are first grouped into their tempered Levi.

**Reference.** Adams, van Leeuwen, Trapa and Vogan, Unitary representations of real reductive groups, Theorem 6.1, (6.4), Proposition 6.6(2), Proposition 14.2 and (14.3). **Direct applications.** [Theorem 3.12](03.md#L142), [Proposition 4.5](04.md#L58), [Proposition 4.10](04.md#L121).

**3. ABPTV normalized intertwiner factorization.** For a reduced Weyl expression, the normalized standard intertwiner is the ordered composition of the corresponding simple-reflection intertwiners, with the inducing datum and parameter transformed by the preceding reflections, as in ABPTV (13.12). The identity holds meromorphically and specializes when all factors are regular.

**Reference.** ABPTV, Equation (13.12), p. 739. **Direct applications.** [Theorem 3.12](03.md#L142).

**4. Selection in stages by Salamanca-Riba and Vogan.** For the nested theta-stable parabolics of Proposition 4.5, the lowest-type correspondence identifies the fine Levi module selected from the original module with the fine Levi module selected from the intermediate Levi module. The algebraic statement records the ambient and relative bijections and their compatibility as subquotient relations in normalized middle-degree induction.

**Reference.** Salamanca-Riba–Vogan, Proposition 2.12 and Theorem 2.13(b); Knapp–Vogan, Theorem 11.77. **Direct applications.** [Proposition 4.5](04.md#L58).

**5. SR–V Proposition 4.1(c): fine principal-series existence.** When G(lambda_a)=G, for each prescribed irreducible module X with a lowest compact type delta attached to lambda_a, and each fine representation gamma occurring in delta restricted to the compact part T of a maximally split Cartan TA, there exists a split character nu such that the same X is a Langlands subquotient of normalized induction from gamma tensor nu, with Harish–Chandra parameter (lambda_a,nu).

**Reference.** Salamanca-Riba–Vogan, Proposition 4.1(c), p. 1088. **Direct applications.** [Lemma 4.4](04.md#L42), [Proposition 4.5](04.md#L58), [Proposition 5.2](05.md#L21).

**6. Wong: unitary classification with a prescribed lowest compact type.** An irreducible Hermitian U(p,q) Harish–Chandra module with real infinitesimal character and a prescribed lowest compact type has a valid block datum realizing that same module, with the prescribed lowest weight.

**Reference.** Wong, Theorem 2.1 and Sections 4.2–4.3. **Direct applications.** [Theorem 3.1](03.md#L10), [Theorem 3.2](03.md#L26).

**7. Manuscript Theorem 3.1: directional unitary signatures.** In the stated spectral-gap cases, a fundamental Hermitian unitary-group module or a specified rectangular or semi-spherical component has a negative vector on the prescribed directional first-level compact type, relative to a positive lowest type. The prescribed parallelogram reversal preserves the selected module exactly when its paired exponents are all nonzero.

**Reference.** Wong, Theorems 5.2 and 5.8, their directional calculations, and Example 4.9; manuscript Theorem 3.1. **Direct applications.** [Lemma 3.3](03.md#L43), [Lemma 3.5](03.md#L63), [Proposition 4.3](04.md#L32).

**8. Manuscript Theorem 3.2: parallelogram and boundary signatures.** For the stated isolated parallelogram exponent alternatives and the interior or exterior spectral-gap boundary cases, the indicated first-level compact type has a negative vector relative to the positive lowest type. The exterior assertion retains the prescribed direction when the smaller-content boundary is strict.

**Reference.** Wong, Theorems 5.2 and 5.8 and the cited boundary calculations; manuscript Theorem 3.2. **Direct applications.** [Lemma 3.3](03.md#L43), [Proposition 4.3](04.md#L32), [Proposition 6.2](06.md#L21).

**9. SR–V Proposition 4.2: discrete-series correspondence.** Fine compact-Cartan representations at lambda_a-rho(u) correspond to actual discrete-series representations of M of Harish–Chandra parameter lambda_a. The correspondence tensors with the canonical character formed from nonimaginary theta-pairs of roots, whose differential is rho(u)-rho(m), and then uses compact-Cartan cohomological induction.

**Reference.** Salamanca-Riba–Vogan, Proposition 4.2, p. 1089. **Direct applications.** [Lemma 4.4](04.md#L42), [Proposition 5.2](05.md#L21).

**10. SR–V Theorem 4.3: compatibility with ordinary induction.** Given the fine principal-series Langlands realization of the prescribed module Z_a, normalized middle-degree cohomological induction is isomorphic to normalized ordinary induction from the corresponding actual discrete-series representation. The continuous character nu is unchanged, and the prescribed lowest-type correspondent X is a Langlands quotient, including when continuous coordinates vanish.

**Reference.** Salamanca-Riba–Vogan, Theorem 4.3, p. 1090. **Direct applications.** [Lemma 4.4](04.md#L42), [Proposition 4.5](04.md#L58), [Proposition 5.2](05.md#L21).

**11. Holomorphic symplectic series and the Knapp–Stein compact realization.** For positive symplectic rank, the holomorphic discrete series of Sp(2m,R) with lowest U(m)-type det^(m+1) enters normalized induction to Sp(2m+2,R). Knapp--Stein's compact-picture theorem supplies the meromorphic standard intertwining family and its parabolic-evaluation, compact-differential, compact-covariance, and source-type normalization identities.

**Reference.** Asgari--Schmidt, Section 3.5; Knapp--Stein, Intertwining Operators for Semisimple Groups, II, Section 1, Theorem 6.6, Proposition 7.1, Lemma 8.3 and Proposition 8.5(v). **Direct applications.** [Lemma 4.8](04.md#L101).

**12. Knapp–Stein existence and normalization for the plane exchange.** For the discrete-series plane of lowest circle weights +/-k, k>=2, and a real line, Knapp--Stein's standard operator on the compact induced module is regular on a nonempty open parameter set. It intertwines the normalized actions of the parabolic and its opposite, fixes the normalized source-type inclusion, and acts on the fixed target-type inclusion by a meromorphic scalar function.

**Reference.** Knapp--Stein, Intertwining Operators for Semisimple Groups, II, Theorem 6.6, Proposition 7.1, Lemma 8.3 and Proposition 8.5(v). **Direct applications.** [Lemma 4.9](04.md#L111).

**13. Commuting algebra of unitary parabolic induction.** Normalized induction inside a split Levi from discrete series modulo the split centre at relative parameter zero has finite-dimensional commuting algebra. Every submodule of the compact-finite representation admits an equivariant retraction.

**Reference.** Knapp and Stein, Intertwining Operators for Semisimple Groups II, Theorem 13.4(iii,iv). Knapp, Commutativity of intertwining operators for semisimple groups, Main Theorem and Section 1. **Direct applications.** [Proposition 4.5](04.md#L58), [Proposition 4.10](04.md#L121).

**14. Normalized standard integrals for associated parabolics.** For discrete inducing coefficients and nonnegative real crossed coroots, the regular compact operators satisfy composition and restriction in stages. Only the crossed parameters enter. The unreflected normalization fixes the fine circle weights and the least degree in the three-dimensional exchange. At the opposite flag one can factor off the unitary comparison in the zero Levi and restrict the positive integral to each irreducible summand.

**Reference.** Knapp and Stein II, Theorem 6.6, Propositions 7.1 and 7.5, Lemma 8.3, Theorem 8.4 and Proposition 8.5. Harish-Chandra's convergence theorem as stated in Wan, Proposition 2.6.1. Arthur, Intertwining operators and residues I, Theorem 2.1 (R2), (R3), (R7). Adams, van Leeuwen, Trapa and Vogan, proof of Proposition 10.7(5) and Proposition 14.2. **Direct applications.** [Proposition 4.5](04.md#L58), [Proposition 4.10](04.md#L121).

**15. Restriction to a compact Levi.** Every vector of a rational representation of a complexified compact Levi lies in the image of an equivariant map from the restriction of a finite-dimensional representation of the ambient complexified compact group.

**Reference.** Arzhantsev, Invariant ideals and Matsushima's criterion, Proposition 2.2 and Lemma 2.5(3), applied to the dual of a finite-dimensional subrepresentation. **Direct applications.** [Proposition 4.10](04.md#L121).

**16. Lowest compact types of positive relative operators.** For strictly positive opposite relative inductions from the same discrete coefficient, a nonzero intertwiner acts on the indicated least compact types of a line exchange, plane exchange or symplectic end by a common nonzero scalar in the unreflected realization.

**Reference.** Adams, van Leeuwen, Trapa and Vogan, Proposition 14.2 and the proof of Proposition 10.7(5). Knapp and Stein II, Proposition 7.5. Asgari and Schmidt, Siegel modular forms and representations, Section 3.5. Molev, Gelfand–Tsetlin bases for classical Lie algebras, Theorem 2.1. **Direct applications.** [Proposition 4.10](04.md#L121).

**17. Normalized intertwining operators for quaternionic ordinary induction.** For the standard modules of Proposition 5.2 and arbitrary real parameters, assume the normalized family of intertwiners, its composition law, regularity on the closed forward cones, and dependence in the compact realization on the crossed parameters. The input includes opposite-parameter duality, reordering for associated parabolics, restriction to rank one, the finite tempered decomposition at zero, and the Langlands image theorem with retention of lowest compact types on each selected tempered summand.

**Reference.** Knapp–Stein, Intertwining Operators for Semisimple Groups II, (1.6), Theorem 6.6, Proposition 7.5, Lemmas 8.1 and 8.3, Theorem 8.4, Proposition 8.5(v) and Theorem 13.4. Adams–van Leeuwen–Trapa–Vogan, Unitary representations of real reductive groups, Theorem 6.1 and Proposition 6.6(2). **Direct applications.** [Proposition 5.3](05.md#L41).

**18. Irreducibility in the good range.** For irreducible inducing data in the good range, normalized cohomological induction in the middle degree is irreducible. In the weakly good range it is irreducible or zero.

**Reference.** Knapp–Vogan, Theorem 0.50, cited on p. 4. **Direct applications.** [Lemma 3.4](03.md#L53), [Lemma 3.5](03.md#L63), [Proposition 9.2](09.md#L21).

**19. The complex classical case.** For a complex classical group use the first-level bound. In the spherical general linear case use the adjoint type with the first complex parameter equal to half the real exponent.

**Reference.** Dong–Wong, §§2–4, cited on pp. 63 and 68. **Direct applications.** [Theorem 1.1](01.md#L12), [Lemma 9.1](09.md#L11).

**20. The unitary case.** The first-level bound for unitary groups is used after extending the central character from the finite intersection to the scalar circle.

**Reference.** Wong, Theorem 5.2 and §7, cited on p. 68. **Direct applications.** [Theorem 1.1](01.md#L12).

**21. Full Levi correspondence and signature comparison.** Use the same ordinary parameters and compact labels for the full Levi correspondent. For corresponding small types with the two forms positive on the chosen lowest types, the ambient negative index is at least the negative index on the full Levi. In real dimension two a single discrete plane has a basic angular character and the induced representation is simple with the prescribed constituent.

**Reference.** Vogan, The unitary dual of GL(n) over an archimedean field, Definition 3.7, Proposition 5.17, (5.18)–(5.31), Lemma 6.9, Definition 6.11, Theorems 6.18(b) and 6.19, Lemmas 7.4, 8.8 and 9.1, Corollary 9.4 and Proposition 10.2(b). See [entry 12](admissions.md). **Direct applications.** [Proposition 9.2](09.md#L21).

**22. The orthogonal two-box rule.** Use the orthogonal Pieri rule with the boundary condition on column lengths and its signed version for the two orientations in even dimension.

**Reference.** Okada, Pieri rules for classical groups, Theorem 3.2(2), Corollaries 3.3 and 3.4 and Remark 3.5. See [entry 12](admissions.md). **Direct applications.** [Proposition 9.2](09.md#L21).

**23. The ordinary quotient in the integral orthogonal case.** For the selected lowest type and its matched continuous parameter use the ordinary quotient with the plane labels and real-line signs in the same order.

**Reference.** Salamanca-Riba–Vogan, Propositions 4.1(c), 4.2 and Theorem 4.3. Adams–van Leeuwen–Trapa–Vogan, (6.4). See [entry 7(a)](admissions.md#7-orthogonal-and-quaternionic-symplectic-groups). **Direct applications.** [Lemma 6.3](06.md#L31), [Proposition 6.4](06.md#L46).

**24. Unitarity on the zero face.** After removal of the common real twists the normalized induction of discrete orthogonal coefficients in the equal-exponent Levi is unitarizable.

**Reference.** Knapp–Stein II, §§1 and 13. See [entry 11](admissions.md). **Direct applications.** [Proposition 6.4](06.md#L46).

**25. Associated operators for integral orthogonal flags.** For the same discrete data use a compatible family of normalized integrals, including the factorization through the zero Levi and the positive image on the selected summand.

**Reference.** Knapp–Stein II, Proposition 7.5, Theorem 8.4 and Proposition 8.5. Arthur, Theorem 2.1. Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1 and Proposition 14.2. See [entry 8(c)](admissions.md). **Direct applications.** [Proposition 6.4](06.md#L46).

</details>
