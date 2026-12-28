# Knapp–Vogan cohomological induction

The [catalogue of formalized properties](CohomologicalInduction/README.md) gives the hypotheses and conclusions of the general constructions and of their applications. The [subject index](SharedGK/README.md) lists the corresponding Lean sources. The [proofs by subject](../docs/knowledge/nodes/RepresentationTheory.CohomologicalInduction/topics.md) start with rational actions and end with the invariant form on a selected subquotient.

The repository includes a reusable library of results on cohomological induction in the sense of Knapp and Vogan, *Cohomological Induction and Unitary Representations* (1995). It extends ABPTV’s library of algebraic $`(\mathfrak g,K)`$-modules. The [general theory](SharedGK.lean) is built separately with `lake build SharedGK` from this directory.

```lean
import SharedGK
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.RealCoveringGroups.HarishChandraPair

#check GK.injectiveResolution
#check GK.projectiveResolution
#check Stable.inductionAdjunction
#check Stable.coinductionAdjunction
#check CompactMap.bernsteinAdjunction
#check CompactMap.zuckermanAdjunction
#check CompactMap.leftCohomologicalInduction
#check CompactMap.rightCohomologicalInduction
```

## Use in another Lean project

The [separate Lake package](CohomologicalInduction/lakefile.toml) reads the same sources as the paper. In a Lean 4.33.0 project with access to the private repository, include the following entry in `lakefile.toml`.

```toml
[[require]]
name = "cohomologicalInduction"
git = "https://github.com/kdwong/FPP-Level-p.git"
rev = "main"
subDir = "lean/CohomologicalInduction"
```

Use `import SharedGK` for the general theory. The [manifest](CohomologicalInduction/lake-manifest.json) specifies the dependencies. The [ABPTV sources](vendor/ABPTV/SOURCES.json) supplying the category are included in the repository. The compact action and the Lie action are those of the original module throughout.

## Definitions

**The category of a pair.** Let $`H=(\mathfrak g,K)`$ be an algebraic Harish–Chandra pair. A module in $`\mathrm{GK}(H)`$ has a rational $`K`$-action and a compatible action of the complex Lie algebra $`\mathfrak g`$. The differential on $`\mathfrak k`$ agrees with the restricted Lie action. A morphism intertwines both actions. We use [ABPTV’s category](vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Category.lean) and its [Serre subcategory](vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Serre.lean) of admissible modules finitely generated over $`U(\mathfrak g)`$. Compact multiplicities refer to the full group, including its components. The [rational representation–comodule equivalence](vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Comodules.lean) supplies the coaction used in calculations.

**The normalized functors.** Let $`J`$ denote the smaller compact group with a compatible map to $`K`$. Suppose $`\mathfrak q=\mathfrak l+\mathfrak u`$ is stable under $`J`$, with an equivariant projection to its Levi subalgebra. For the left functor also fix the opposite subalgebra $`\overline{\mathfrak q}`$ and its compatible projection. For a Levi module $`Z`$ let $`Z^\#=Z\otimes\bigwedge^{\mathrm{top}}\mathfrak u`$. Inflate it along the corresponding Levi projection. Write $`\Pi`$ for Bernstein’s functor and $`\Gamma`$ for Zuckerman’s functor. For $`n\geq0`$ the [left](SharedGK/Derived.lean) and [right](SharedGK/RightDerived.lean) constructions are
$$
\mathcal L_{\mathfrak q,n}(Z)=L_n\Pi\!\left(U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z^\#\right),\qquad
\mathcal R^n_{\mathfrak q}(Z)=R^n\Gamma\!\left(\operatorname{Coind}^{\mathfrak g}_{\mathfrak q}(Z^\#)_{\mathrm{rat}}\right).
$$
The subscript denotes the rational part for the smaller compact group. The resolutions are in the ambient category. Their terms need not be Harish–Chandra objects. The derived constructions here use modules in the first universe.

## Particular imports

| Mathematical assertion | Import |
| --- | --- |
| Lie and compact adjunctions, resolutions, determinant normalization and the two derived functors | `SharedGK` |
| Derived compact change of groups | `SharedGK.CompactBaseChange` |
| Positive-degree vanishing for an unchanged compact group | `SharedGK.FixedCompactGroup` |
| Degree-zero isomorphisms for the full parabolic | `SharedGK.FullLeft` and `SharedGK.FullParabolic` |
| The compact maps and their images in subquotients | `SharedGK.LeftBottomLayer` and `SharedGK.DirectBottomLayer` |
| Comparison for the intermediate Levi | `SharedGK.LeftCorrespondence` |
| Hermitian multiplicity spaces and inertia | `SharedGK.MultiplicitySpaces` and `SharedGK.MultiplicityDimension` |
| The application with both signature inequalities | `AlgebraicFPP` |

## The selected constituent

The [bottom-layer construction](SharedGK/LeftBottomLayer.lean) uses a compatible Cartan, positive roots and parabolic. For a selected subquotient represented by $`M\xleftarrow{i}N\xrightarrow{p}X`$, the image of the compact map $`b`$ in $`X`$ is $`p(i^{-1}(\operatorname{im}b))`$. This prescription is meaningful without making $`X`$ a quotient of all of $`M`$.

The [proof of Theorem 2.3](verification/README.md) compares these images and the forms on compact multiplicities. It lists the extra algebraic and real-form hypotheses. The implication from good range to irreducibility of the entire induced module in subsequent applications is a separate input.

[Paper blueprint](../FPP.md) · [Formalized properties](CohomologicalInduction/README.md) · [Proofs of the comparison and signature results](CohomologicalInduction/Proofs.md)
