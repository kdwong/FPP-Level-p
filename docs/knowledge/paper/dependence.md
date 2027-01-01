# Logical dependence of the principal results

The proofs of [Theorem 1.1](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L77) and [Corollary 10.2](../../../lean/AlgebraicFPP/ClassicalReferences.lean#L88) use the same eighteen external results. Their [statements](../../../lean/verification/theorem-statements.txt#L358-L374) assume the same three hypotheses concerning the genuine series in §7. These hypotheses enter through orthogonal descent. The special linear cases in §9 are independent of them.

All [seven milestones](../../../README.md#milestones) are complete under these assumptions. The [statement catalogue](../../../MAIN_THEOREM_PRESERVATION.md) specifies the scope of each intermediate result.

## Which assumptions are used

The numbers refer to the [catalogue of assumptions](admissions.md). The list for each declaration includes all uses through intermediate results. Entry 6 combines two Lean assumptions, the fine classification and the split symplectic quotient.

| Scope | Entries | Number of assumptions |
| --- | --- | ---: |
| Integral projection in §6 | 5, 7(a), 8(c), 11 | 4 |
| Both general linear cases of §9 | 2, 3(b) | 2 |
| Real general linear case only | 12(a) | 1 |
| Quaternionic general linear case only | 12(b) | 1 |
| Remaining entries in the combined deduction | 1, 3(a), 4, 6 (two assumptions), 7(b), 8(a), 8(b), 9, 10 | 10 |

The two combined results have the same eighteen external assumptions. The [theorem table](../../../lean/verification/theorems.tsv) records all 92 declarations examined here. The last column gives the first line of each declaration in the [dependency list](../../../lean/verification/dependencies.txt). An empty third column means that the declaration uses no axioms beyond Lean’s propositional extensionality, classical choice and quotient soundness. Hypotheses quantified in the statement are separate. The [complete lists](../../../lean/verification/dependencies.txt) retain the logical axioms.

| Proved result | Assumptions |
| --- | --- |
| [Theorem 2.3, both signs on multiplicity spaces](../../../lean/verification/README.md) | None. See the separate verification of this theorem. |
| [The integral projection given its four standard inputs](../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L12) | None. The inputs are hypotheses here. |
| [Integral projection for trivial common full rotation](../../../lean/verification/dependencies.txt#L18) | 5, 7(a), 8(c), 11 |
| [Lemma 9.1 over the reals and the quaternions](../../../lean/verification/dependencies.txt#L117) | None |
| [Lemma 9.1 over the complex numbers](../../../lean/verification/dependencies.txt#L119) | 3(b) |
| [The trace comparison for one factor](../../../lean/AlgebraicFPP/VoganLeviComparison.lean) | None. The comparison with the entire Levi is a hypothesis. |
| [Restriction of full plane induction to the positive component](../../../lean/AlgebraicFPP/RealPlaneInduction.lean) | None. The full compact picture and normalized differential are hypotheses. |
| [Orthogonal labels and angular characters](../../../lean/verification/dependencies.txt#L80) | 3(b), 12(a) for the real case. 3(b), 12(b) for the quaternionic case. |
| [Proposition 9.2, full real group in dimension two](../../../lean/verification/dependencies.txt#L246) | 3(b), 12(c) |
| [Proposition 9.2, real dimension at least three](../../../lean/verification/dependencies.txt#L123), [the prescribed orthogonal type](../../../lean/verification/dependencies.txt#L256) and [Theorem 1.1, real special linear case of rank at least two](../../../lean/verification/dependencies.txt#L135) | 2, 3(b), 12(a) |
| [Proposition 9.2, quaternionic](../../../lean/verification/dependencies.txt#L129) and [Theorem 1.1, quaternionic special linear case](../../../lean/verification/dependencies.txt#L141) | 2, 3(b), 12(b) |
| [Reduction with the other classical hypotheses explicit](../../../lean/verification/dependencies.txt#L97) | 3(b), 5, 7(a), 8(c), 11, 12(a), 12(b) |
| [Theorem 1.1](../../../lean/verification/dependencies.txt#L197) and [Corollary 10.2](../../../lean/verification/dependencies.txt#L218) under the three hypotheses below | All eighteen |

The [real group in dimension two](Justification.md#the-real-group-in-dimension-two) is separate from the two combined deductions. Its proof uses the general [factor comparison](../../../lean/AlgebraicFPP/VoganAngularTransfer.lean) with entry 3(b) as an argument. This accounts for 3(b) in the [printed dependencies](../../../lean/verification/dependencies.txt#L241) even though only real character factors occur in that case.

## The three hypotheses of Section 7

The three arguments of [the combined deduction](../../../lean/verification/theorem-statements.txt#L358) are the following propositions.

1. [PlaneInductionTheorems](../../../lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L41) specifies the ordinary series and comparisons for the genuine plane coefficients, including the Hermitian criterion.
2. [SplitOrdinaryCorrespondence](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L29) specifies the constituent for the split fine ordinary series at the oriented parameter.
3. [FinePrincipalIntegrals](../../../lean/AlgebraicFPP/PrincipalCorrespondence.lean#L66) specifies the normalized comparisons and the assertions about commuting algebras, images and equivalence for the genuine fine coefficient.

The [orthogonal descent](../../../lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L32) combines these arguments with the integral result. They are not among the eighteen axioms. Consequently the two combined statements are conditional even after all the entries of the catalogue are granted.

## From the external statements to the conclusions

For the spherical complex case, [entry 3(b)](admissions.md#3-the-complex-classical-case-and-its-spherical-specialization) uses the parameter $`\xi=\nu/2`$, where $`\nu`$ is the exponent. In §9 the external signature comparison concerns the whole Levi. Tensoring with positive lowest lines gives the single-factor inequality. The compact restriction to the positive component is deduced from the full plane induction, including when the list contains degree-one limit planes.

The [external statements](../../../lean/verification/axiom-statements.txt), [principal theorem statements](../../../lean/verification/theorem-statements.txt) and [axiom dependencies](../../../lean/verification/dependencies.txt) are the outputs of [ExternalChecks](../../../lean/AlgebraicFPP/ExternalChecks.lean). The first file prints the names and types of the nineteen axioms. The catalogue links each type to the definition of its proposition. To display the statements and dependencies in the present source layout, run `lake build +AlgebraicFPP.ExternalChecks` from `lean/`.

**Scope of the verification.** Lean 4.33.0 checked the 43 files of this update at `--trust=0` using the existing compiled library. In that library the import now named `SharedGK.Modules.Basic` was named `SharedGK.Basic`. The checked sources and the published sources agree after this substitution. This was a check of the affected files against the existing library. The [separate kernel verification of Theorem 2.3](../../../lean/verification/README.md) has a different scope.
