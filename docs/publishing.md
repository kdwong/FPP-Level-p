# Local blueprint and publication

The [paper blueprint](../FPP.md), [numbered statements](../MAIN_THEOREM_PRESERVATION.md) and [admitted results](knowledge/paper/admissions.md) follow the [manuscript](../paper/FPP_Classical.pdf). Each section under `docs/knowledge/paper/` has the corresponding two-digit number. Write the mathematical statement and proof first. Use a separate `### Lean verification` heading for the declarations and their precise scope.

## Progress page

Open [progress.html](../progress.html) locally for the report, milestones, assumptions and interactive graph. Links to the formal sources open the corresponding files on GitHub. From the repository root run

```sh
python scripts/update_progress.py
```

This uses Python, PyYAML and Graphviz with `dot` on the path. The section headings, the [status assessments](knowledge/paper/status.json) and the [assumptions](knowledge/paper/admissions.json) determine the report. The [project record](progress.json) supplies the milestones and identifies the source PDF. The command also synchronizes the milestone checklist in the README.

The milestones concern the proof of Theorem 1.1 and Corollary 10.2 under the [stated assumptions](knowledge/paper/dependence.md). For an application of a numbered result, the project record names the precise Lean declaration required. The checklist requires that declaration among the proofs for the entry. The orthogonal case and the final deduction also require all three hypotheses of §7. The [statement catalogue](../MAIN_THEOREM_PRESERVATION.md) identifies the applications and records the other numbered results separately.

The arrows give the mathematical prerequisites in the paper. The [formal references](knowledge/paper/lean-dependencies.json) record the selected declarations. The paths for Theorem 2.3 use the constants occurring in the Lean statements and proofs. The [verification instructions](../lean/verification/README.md) describe the independent check.

## Complete blueprint

Use the same mdblueprint checkout and Python environment as ABPTV. Set `MDBLUEPRINT_ROOT` to that checkout, or give its directory with the option `--mdblueprint-root`. From the repository root run

```sh
python scripts/refresh_blueprint.py
python scripts/open_blueprint.py --prepared
```

The first command checks the mathematical entries, verifies references in both directions and prepares the complete site outside the repository. The second serves the rendered statements, proofs, source listings and dependency graph on the local computer. A different output directory can be specified with `--site` for both commands. Regenerating the blueprint does not invoke Lean.

## Source checks

```sh
python -m unittest discover -s tests
cd lean
python verification/check.py --sources-only
```

The first command checks the numbering, manuscript page references, local links, declarations, assumptions and milestones. The second compares the files used by Theorem 2.3 with the recorded digests. Only a separate Lean check verifies a changed proof.
