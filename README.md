# FPP: Vogan’s fundamental parallelepiped conjecture for classical groups

A Lean formalization of [*Vogan’s fundamental parallelepiped conjecture for classical groups*](paper/FPP_Classical.pdf), the 70-page manuscript of 12 December 2026.

[Paper blueprint](FPP.md) · [Progress](progress.html) ·
[Assumptions and references](docs/knowledge/paper/admissions.md) ·
[Logical dependence](docs/knowledge/paper/dependence.md) ·
[Statement catalogue](MAIN_THEOREM_PRESERVATION.md) ·
[Local reading and build instructions](docs/publishing.md)

## Main result

**[Theorem 1.1](docs/knowledge/paper/01.md#L12) (Indefiniteness on the first noncompact level).** Let $`G`$ be a connected linear real Lie group with simple Lie algebra of classical type. Fix a Cartan involution $`\theta`$, put $`K=G^\theta`$, and write $`\mathfrak g=\mathfrak k\oplus\mathfrak p`$ for the complexified Cartan decomposition.

Let $`X`$ be an irreducible Hermitian $`(\mathfrak g,K)`$-module with real infinitesimal character $`\Lambda`$, dominant for a system of simple roots $`\Pi`$. Its [first noncompact level](docs/knowledge/paper/02.md#L12) $`X_{\leq\mathfrak p}`$ is the sum, over all lowest $`K`$-types $`V_\mu`$ of $`X`$, of their full isotypic components and those of all constituents of $`V_\mu\otimes\mathfrak p`$.

Suppose that $`X`$ is not cohomologically induced in the weakly good range from any proper $`\theta`$-stable parabolic subalgebra. Then for every nonzero invariant Hermitian form $`B`$ on $`X`$,

```math
\max_{\alpha\in\Pi}\langle\Lambda,\alpha^\vee\rangle>1
\quad\Longrightarrow\quad
\exists\,v,w\in X_{\leq\mathfrak p},\qquad B(v,v)>0>B(w,w).
```

**Proof under the stated assumptions.** Lean verifies [Theorem 1.1](lean/AlgebraicFPP/ClassicalReferences.lean#L77) and [Corollary 10.2](lean/AlgebraicFPP/ClassicalReferences.lean#L88) assuming the same [eighteen external results](docs/knowledge/paper/dependence.md#which-assumptions-are-used) and [three hypotheses on the genuine series in §7](docs/knowledge/paper/admissions.md#the-three-hypotheses-of-section-7). The three hypotheses enter through the orthogonal case.

## Milestones

All seven stages of this proof are complete under the stated assumptions. Each check refers to the deduction needed for Theorem 1.1 or its product corollary. The [statement catalogue](MAIN_THEOREM_PRESERVATION.md) specifies where the proof uses a special case of a numbered result.

<!-- BEGIN FPP MILESTONES -->

- [x] **M0** One Lean project and a blueprint for all ten sections.
- [x] **M1** Lowest types, first-level positivity and the bottom-layer signature inequalities (§2, Theorem 2.3).
- [x] **M2** Unitary witnesses, compact-picture calculations and deformation with transfer (§3).
- [x] **M3** The split and quaternionic symplectic cases (§§4–5).
- [x] **M4** The real orthogonal, genuine spin and quaternionic orthogonal cases (§§6–8), assuming the three hypotheses of §7.
- [x] **M5** General linear groups and the remaining real forms of type A (§9).
- [x] **M6** Finite central coverings, Theorem 1.1 and Corollary 10.2 (§10), assuming the three hypotheses of §7.

<!-- END FPP MILESTONES -->

## The algebraic library

The repository includes a reusable [library of results on Knapp–Vogan cohomological induction](lean/CohomologicalInduction.md). It extends the [ABPTV library of algebraic $`(\mathfrak g,K)`$-modules](https://github.com/kdwong/ABPTV/blob/main/lean/HarishChandra.md). The two projects use the same abelian category and the same Harish–Chandra subcategory. The [general theory](lean/SharedGK.lean) can be built separately with `lake build SharedGK` from `lean/`.

The **[directory of results and proofs](lean/CohomologicalInduction.md#results-and-proofs)** links each result to its Lean proof. The [subject index](lean/SharedGK/README.md) lists the 17 proof folders. The [catalogue](lean/CohomologicalInduction/README.md) states the hypotheses of each result.

| Subject | Results |
| --- | --- |
| [Algebraic modules](lean/CohomologicalInduction/README.md#algebraic-modules) | Rational actions, admissibility, subquotients and recovery from Hecke actions |
| [Adjunctions and derived functors](lean/CohomologicalInduction/README.md#adjunctions-and-derived-functors) | Lie induction and coinduction, the Bernstein and Zuckerman adjunctions, resolutions, normalization and change of compact group |
| [Parabolic induction](lean/CohomologicalInduction/README.md#parabolic-induction) | Infinitesimal characters, vanishing, induction in stages, the middle-degree comparison and Hermitian duality |
| [Lowest types and signatures](lean/CohomologicalInduction/README.md#lowest-types-and-signatures) | The selected constituent, equality of bottom-layer images and both multiplicity inequalities in Theorem 2.3 |

[Mathematical blueprint](docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/topics.md) · [Proof of equation (1)](lean/CohomologicalInduction/Proofs.md) · [Use in another project](lean/CohomologicalInduction.md#use-in-another-lean-project)

## Supporting results

[Theorem 2.3](docs/knowledge/paper/02.md) concerns the selected simple subquotient of **left** derived induction in degree $`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. The two inequalities in (1) compare the positive and negative indices on compact multiplicity spaces. The [proof record](lean/verification/README.md) specifies the algebraic Cartan data, the hypotheses on the groups and the normalization of the forms.

[Theorem 3.12](docs/knowledge/paper/03.md#L142) gives the deformation argument under (D1)–(D5). Equation (4) supplies the dominance and tensor occurrence required for transfer to the first noncompact level. The [family arguments](MAIN_THEOREM_PRESERVATION.md#section-4) specify the quotient and the compact types on which the signs are compared.

## Build

```sh
cd lean
lake build
```

The default target `AlgebraicFPP` checks Theorem 2.3 and its prerequisites. The following target checks the [classical deductions](lean/AlgebraicFPP/ClassicalReferences.lean) and displays the [external statements](lean/verification/axiom-statements.txt), principal theorem statements and dependencies of the selected declarations.

```sh
lake build +AlgebraicFPP.ExternalChecks
```

The project uses Lean 4.33.0 and the [included ABPTV revision](lean/vendor/ABPTV/SOURCES.json).
