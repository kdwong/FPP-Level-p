# FPP: Vogan’s fundamental parallelepiped conjecture for classical groups

A Lean formalization of [*Vogan’s fundamental parallelepiped conjecture for classical groups*](paper/FPP_Classical.pdf), the 70-page manuscript of 12 December 2026. The goal is to formalize the whole paper, including its definitions, proofs and required foundations. **Theorem 1.1** is the first-level signature bound. **Theorem 2.3** supplies the lowest-type correspondence and the bottom-layer inequalities used in the proof.

[Paper blueprint](FPP.md) · [Progress](progress.html) · [Admitted results](docs/knowledge/paper/admissions.md) · [Statement catalogue](MAIN_THEOREM_PRESERVATION.md) · [Local reading instructions](docs/publishing.md)

The [statement catalogue](MAIN_THEOREM_PRESERVATION.md) covers the 44 numbered entries in all ten sections. The six unnumbered family arguments appear at the ends of §§4–9. [Theorem 2.3](lean/verification/README.md) has been verified in Lean. The [reduction of Theorem 1.1 to the classical cases and the product deduction of Corollary 10.2](lean/verification/ClassicalCases.md) have been verified in Lean under the hypotheses listed there. The full assertions remain open in the formalization.

## Milestones

<!-- BEGIN FPP MILESTONES -->

- [x] **M0** One Lean project and a blueprint following the ten sections of the paper.
- [x] **M1** Lowest types, first-level positivity and the bottom layer (§2.1–2.2, Theorem 2.3).
- [ ] **M2** Unitary witnesses, compact-picture calculations and deformation (§3).
- [ ] **M3** Split and quaternionic symplectic groups (§§4–5).
- [ ] **M4** Real orthogonal groups, genuine spin and quaternionic orthogonal groups (§§6–8).
- [ ] **M5** General linear groups and the remaining real forms of type A (§9).
- [ ] **M6** Central coverings, Theorem 1.1 and the product case (§10).

<!-- END FPP MILESTONES -->

## The algebraic library

The repository includes a reusable [library of results on Knapp–Vogan cohomological induction](lean/CohomologicalInduction.md). It extends the [ABPTV library of algebraic $`(\mathfrak g,K)`$-modules](https://github.com/kdwong/ABPTV/blob/main/lean/HarishChandra.md). The two projects use the same abelian category and the same Harish–Chandra subcategory. The [general theory](lean/SharedGK.lean) can be built separately with `lake build SharedGK` from `lean/`.

The **[directory of results and proofs](lean/CohomologicalInduction.md#results-and-proofs)** links each result to its Lean proof. The [subject index](lean/SharedGK/README.md) lists the 17 proof folders. The [catalogue](lean/CohomologicalInduction/README.md) states the hypotheses of each result.

| Subject | Principal results |
| --- | --- |
| [Algebraic modules](lean/CohomologicalInduction/README.md#algebraic-modules) | Rational actions, admissibility, subquotients and recovery from Hecke actions |
| [Adjunctions and derived functors](lean/CohomologicalInduction/README.md#adjunctions-and-derived-functors) | Lie induction and coinduction, the Bernstein and Zuckerman adjunctions, resolutions, normalization and change of compact group |
| [Parabolic induction](lean/CohomologicalInduction/README.md#parabolic-induction) | Infinitesimal characters, vanishing, induction in stages, the middle-degree comparison and Hermitian duality |
| [Lowest types and signatures](lean/CohomologicalInduction/README.md#lowest-types-and-signatures) | The selected constituent, equality of bottom-layer images and both multiplicity inequalities in Theorem 2.3 |

[Mathematical blueprint](docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/topics.md) · [Proof of equation (1)](lean/CohomologicalInduction/Proofs.md) · [Use in another project](lean/CohomologicalInduction.md#use-in-another-lean-project)

## Scope of the proofs

For an irreducible Hermitian module $`X`$ write $`X_{\leq\mathfrak p}`$ for the sum of the full isotypic spaces of the lowest $`K`$-types $`V_\mu`$ and of the constituents of $`V_\mu\otimes\mathfrak p`$. [Theorem 1.1](docs/knowledge/paper/01.md) asserts that the form takes both signs on this subspace when the dominant real infinitesimal character lies outside the fundamental parallelepiped and $`X`$ has no proper weakly good cohomological induction realization.

[Theorem 2.3](docs/knowledge/paper/02.md) concerns the selected simple subquotient of **left** derived induction in degree $`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. The two inequalities in (1) compare the positive and negative indices on compact multiplicity spaces. The [proof record](lean/verification/README.md) specifies the algebraic Cartan data, the hypotheses on the groups and the normalization of the forms.

[Theorem 3.12](docs/knowledge/paper/03.md) uses the hypotheses (D1)–(D5). The family arguments must identify the selected constituent and verify the local intertwining conditions, dominance and tensor occurrence in each case. The [record of assumptions](docs/knowledge/paper/admissions.md) distinguishes cited inputs from the deductions that use them.

## Build

```sh
cd lean
lake build
```

The default target `AlgebraicFPP` checks Theorem 2.3 and its prerequisites. The [statement catalogue](MAIN_THEOREM_PRESERVATION.md) records the scope of the numbered results. To check the [classical cases](lean/verification/ClassicalCases.md) and display the dependencies of the selected declarations, use the following target from the same directory.

```sh
lake build +AlgebraicFPP.Applications
```

The project uses Lean 4.33.0 and the [included ABPTV revision](lean/vendor/ABPTV/SOURCES.json).
