# FPP Level p

An algebraic Lean blueprint for *First-level signatures outside the fundamental parallelepiped for classical groups*, revised 29 November 2026. The paper catalogue follows the numbered-result and supporting-lemma organization of [ABPTV](https://github.com/kdwong/ABPTV/tree/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge).

[Revised manuscript (PDF)](paper/FPP_Classical_Corrected_Proofs.pdf) · [Main theorem and intended Lean statement](docs/knowledge/paper/01.md#result-1-1) · [Complete paper catalogue](docs/knowledge/topics.md) · [Order of formalization](docs/knowledge/development.md) · [Printable blueprint](docs/outline/FPP-algebraic-blueprint.pdf) · [Offline reader](progress.html)

## Main theorem

Let $G_0$ be a connected linear group with simple classical real Lie algebra, let $K$ be the complexification of a maximal compact subgroup, and write $\mathfrak g=\mathfrak k\oplus\mathfrak p$ for the complexified Cartan decomposition. Let $X$ be an irreducible Hermitian Harish–Chandra $(\mathfrak g,K)$-module of real infinitesimal character. Denote its dominant parameter by $\Lambda$ and its nondegenerate invariant Hermitian form by $H$. For an irreducible compact type $\tau$, let $X[\tau]$ be its full isotypic space. Let $L(X)$ be the occurring types minimizing $\|\mu+2\rho_c\|^2$, where $\rho_c$ is the half-sum of positive compact roots. Put

$$
X_{\leq\mathfrak p}=\sum_{\mu\in L(X)}
\left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes\mathfrak p}X[\tau]\right).
$$

**Theorem 1.1 (formalization target).** Suppose that $X$ admits no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root of the full complex root system, then $H$ takes both signs on $X_{\leq\mathfrak p}$.

Here a realization consists of an irreducible Levi module $Z$ and an isomorphism $X\simeq R^S_{\mathfrak q}(Z)$, where $\mathfrak q=\mathfrak l+\mathfrak u$ is proper and $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. Write $\lambda_Z$ for the inducing infinitesimal character in the chosen positive system and $\rho(\mathfrak u)$ for the half-sum of the nilradical roots. The weakly good inequalities are

$$
\operatorname{Re}\langle\lambda_Z+\rho(\mathfrak u),\beta^\vee\rangle\ge0
\qquad(\beta\in\Delta(\mathfrak u)).
$$

## Present extent of the proof

The catalogue covers 51 numbered entries, including the three remarks, with 27 supporting entries. Theorem 1.1 and the numbered paper results await Lean proofs. Three supporting entries have Lean proofs.

- [FirstLevel.lean](lean/ClassicalFPP/FirstLevel.lean) proves that opposite signs on the indicated full isotypic spaces suffice, for a supplied compact-type family and norm.
- [Image.lean](lean/ClassicalFPP/Image.lean) proves that the image of postcomposition by an intertwiner on a compact multiplicity space is canonically the multiplicity space of its image, for a completely reducible source. The representation-theoretic identification with the irreducible Langlands quotient is a [separate theorem](docs/knowledge/staged/ClassicalFPP.Foundations/image.md).
- [WeaklyGoodRange.lean](lean/ClassicalFPP/WeaklyGoodRange.lean) defines the weak inequalities on the shifted real pairings. For an indexed family of realizations it proves that exclusion of all weakly good realizations excludes every strictly good one.

The proof of [Theorem 2.8](docs/knowledge/paper/02.md#result-2-8) is shared by the residual families. [Appendix B](docs/knowledge/paper/B.md) identifies the singular-face and bottom-layer assertions required in each application. The proposed end calculation for genuine spin representations is recorded in [Lemma 9.1](docs/knowledge/paper/09.md#result-9-1).

## Reading and verification

The [offline progress page](progress.html) follows the ABPTV format. Expand a chapter and select a result to read its statement, proof plan, and sources. The dependency graph at the bottom has an arrow from each prerequisite to each result that uses it. Select a result under **Focus** to see its immediate prerequisites and the results that depend on it. Selecting a node opens the corresponding entry. The mathematics and graph are included in the downloaded HTML file.

The [paper chapters](docs/knowledge/topics.md), [proof-status register](docs/knowledge/paper/status.json), and [admission register](docs/knowledge/paper/admissions.json) can also be read on GitHub.

From the `lean` directory, `lake build` builds the local library with Lean 4.33.0 and the pinned ABPTV dependency. Access to the private ABPTV repository is required. The three local modules and their joint import have been checked against precompiled dependencies at the pinned revision.

The supporting pages and their dependency graph use [mdblueprint](https://github.com/gametheoryinlean/mdblueprint/tree/5a0878ca0c0d9e0d3904c4bd134b6613b023b449). With that version installed, run the following commands from the repository root.

~~~sh
python -m tools.knowledge.check docs/knowledge --strict-lean-placeholders
python -m tools.knowledge.publish docs/knowledge site
~~~

To regenerate the offline progress page from the same chapters and supporting entries, run `python scripts/update_progress.py` from the repository root. This requires Python 3.10 or later with PyYAML, Graphviz (`dot`), and Node.js with KaTeX (the published page uses 0.16.22). A separate installation of KaTeX may be supplied with `--katex /path/to/katex/dist/katex.js`.
