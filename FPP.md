# Formalization blueprint for Vogan’s fundamental parallelepiped conjecture for classical groups

The blueprint follows the [70-page manuscript of 12 December 2026](paper/FPP_Classical.pdf). Lean proves [Theorem 1.1](docs/knowledge/paper/01.md#L12) and [Corollary 10.2](docs/knowledge/paper/10.md) under the [eighteen external results](docs/knowledge/paper/dependence.md#which-assumptions-are-used) and the [three hypotheses of §7](docs/knowledge/paper/admissions.md#the-three-hypotheses-of-section-7). These hypotheses concern induction from genuine plane representations, ordinary correspondence for the split constituent and normalized intertwining operators on fine principal series.

| Section | Numbered results | Pages |
| --- | --- | --- |
| 1 | [Introduction](docs/knowledge/paper/01.md) | [1–2](paper/FPP_Classical.pdf#page=1) |
| 2 | [Preliminaries](docs/knowledge/paper/02.md) | [2–6](paper/FPP_Classical.pdf#page=2) |
| 3 | [The signatures of K-types](docs/knowledge/paper/03.md) | [6–20](paper/FPP_Classical.pdf#page=6) |
| 4 | [The split symplectic group](docs/knowledge/paper/04.md) | [20–31](paper/FPP_Classical.pdf#page=20) |
| 5 | [The quaternionic symplectic group](docs/knowledge/paper/05.md) | [31–38](paper/FPP_Classical.pdf#page=31) |
| 6 | [Real orthogonal groups](docs/knowledge/paper/06.md) | [38–46](paper/FPP_Classical.pdf#page=38) |
| 7 | [Genuine spin representations](docs/knowledge/paper/07.md) | [46–57](paper/FPP_Classical.pdf#page=46) |
| 8 | [Quaternionic orthogonal groups](docs/knowledge/paper/08.md) | [57–62](paper/FPP_Classical.pdf#page=57) |
| 9 | [The remaining real forms of Type A](docs/knowledge/paper/09.md) | [62–67](paper/FPP_Classical.pdf#page=62) |
| 10 | [Central coverings and the main theorem](docs/knowledge/paper/10.md) | [67–70](paper/FPP_Classical.pdf#page=67) |

The [statement catalogue](MAIN_THEOREM_PRESERVATION.md) gives the scope of the Lean proof for each of the 44 numbered entries. In thirteen instances the proof establishes the implication used in the argument. The corresponding entry gives the full manuscript statement separately. The [supporting results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/topics.md) include the six unnumbered arguments concluding §§4–9.

The [catalogue of assumptions](docs/knowledge/paper/admissions.md) gives the statements and references. The [dependency table](docs/knowledge/paper/dependence.md) records their uses. Entry 12(c) occurs only in the separate real degree-two case of Proposition 9.2. The [seven milestones](README.md#milestones) and the [progress page](progress.html) refer to the proof under the stated assumptions.

### Algebraic arguments for the first-level bound

Write $`\mathfrak g=\mathfrak k\oplus\mathfrak p`$ for the complexified Cartan decomposition. Let $`\Pi`$ be the simple roots of a chosen positive system and take the dominant representative $`\Lambda`$ of a real infinitesimal character. The question in [Theorem 1.1](docs/knowledge/paper/01.md) is whether
```math
\langle\Lambda,\alpha^\vee\rangle>1\quad\text{for some }\alpha\in\Pi
```
forces a change of sign on $`X_{\leq\mathfrak p}`$, provided that $`X`$ has no proper weakly good realization. The subspace in [Definition 2.1](docs/knowledge/paper/02.md) contains every copy of the indicated compact types. Even when the lowest type occurs once, a neighbouring type may be absent or may have multiplicity greater than one.

**The bottom layer.** For a lowest type of highest weight $`\mu`$ and a compatible $`\theta`$-stable parabolic $`\mathfrak q=\mathfrak l+\mathfrak u`$, put $`\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)`$. Let $`Z`$ denote the corresponding irreducible Levi module. In [Theorem 2.3](docs/knowledge/paper/02.md) the selected subquotient is formed in degree $`\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. For compatible invariant forms the positive and negative indices satisfy
```math
\bigl(p_Z(\xi+\Delta),q_Z(\xi+\Delta)\bigr)
\ \leq
\ \bigl(p_X(\mu+\Delta),q_X(\mu+\Delta)\bigr)
```
in the componentwise order whenever $`\xi+\Delta`$ occurs and $`\mu+\Delta`$ is dominant for $`K`$. The [formal proof](lean/verification/README.md) constructs the corresponding object and the comparison on the compact intertwiner spaces. It covers the full parabolic by natural isomorphisms with the identity.

**Deformation.** Let $`J(v)`$ be the irreducible constituent containing a prescribed lowest type in a real parabolic induction. On the multiplicity space of a type $`\tau`$, the factorization in [Theorem 3.12](docs/knowledge/paper/03.md) has an internal factor $`B_\tau`$ independent of $`v`$ and an injective complementary factor $`C_\tau(v)`$. Thus $`\ker(C_\tau(v)B_\tau)=\ker B_\tau`$. The rank of the image stays constant even when the internal factor is singular. The projected Gram matrices then give constant indices. A negative leading coefficient gives a negative vector for large $`v`$, hence a negative index at zero. Equation (1) transfers the signs once the ambient dominance and tensor condition (4) hold.

**Application to the classical families.** In [§4](docs/knowledge/paper/04.md) the moving real lines are divided according to their parity. In [§5](docs/knowledge/paper/05.md) the relevant quaternionic compact degrees are zero and one. The orthogonal arguments in [§6](docs/knowledge/paper/06.md) and [§7](docs/knowledge/paper/07.md) distinguish integral rows from genuine half-integral rows. The latter require preservation of orientation parity at equal exponents. In [§8](docs/knowledge/paper/08.md) the sign of a determinant character determines the permissible exterior-square direction. [§9](docs/knowledge/paper/09.md) passes through spherical general linear factors and then to connected groups. [§10](docs/knowledge/paper/10.md) treats finite central coverings, the other linear forms and products.

### Knapp–Vogan cohomological induction

The [reusable theory](lean/CohomologicalInduction.md) begins with the algebraic Harish–Chandra category of ABPTV. The [directory of results and proofs](lean/CohomologicalInduction.md#results-and-proofs) gives the principal theorems and links to the [proof folders](lean/SharedGK/README.md). The [mathematical blueprint](docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/topics.md) and [catalogue of formalized results](lean/CohomologicalInduction/README.md) specify the Cartan, highest-weight and real-form hypotheses used for the bottom layer. The [verification record](lean/verification/README.md) and [formal dependencies](docs/knowledge/paper/lean-dependencies.json) give the scope of the checked application.

See the [project overview](README.md) for the build and [local reading instructions](docs/publishing.md) for the complete blueprint.
