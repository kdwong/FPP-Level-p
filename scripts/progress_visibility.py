"""Select the paper entries, their direct supporting results and the principal induction theorems."""

import re


# Only these substantive results get individual cohomological-induction entries.
PRINCIPAL = {
    "algebraic_injective_resolutions": "Existence of normalized cohomological induction",
    "zuckerman_resolution_independence": "Independence of the realization of cohomological induction",
    "bernstein_zuckerman_compact_multiplicity": "The middle-degree Bernstein–Zuckerman comparison",
    "normalized_hermitian_factorization": "Hermitian self-duality and the compact bottom-layer map",
}

PRINCIPAL_PROOFS = {
    "algebraic_injective_resolutions": [("Proof of existence", "RationalResolution")],
    "zuckerman_resolution_independence": [("Proof of independence", "NormalizedInductionUnique")],
    "bernstein_zuckerman_compact_multiplicity": [("Proof of the comparison", "BernsteinZuckermanAmbientComparison")],
    "normalized_hermitian_factorization": [("Proof of Hermitian self-duality", "GoodRangeCohomologicalHermitian"),
                                         ("Construction of the bottom-layer map", "CohomologicalBottomLayerMap")],
}

# These topics also occur inside the induction proofs, but describe separate
# mathematics used in the FPP project. They keep their own statements and sources.
SHARED = set("""
    classical_pair_def classical_coroot_coordinates pair hc_module_def
    algebraic_hc_subquotients rational_pair_subquotients real_parameter_def
    roots character dominant_character_uniqueness first_level_core rational_level_def
    level lowest_type_existence lowest_weight_lattice rational_highest_weights
    compact compact_points_integral compact_positive_forms compact_rational_splitting
    compact_real_points compact_restriction_semisimple compact_section_evaluation
    compact_torus_separation compact_type_exhaustion rational_compact_multiplicity
    rational_isotypic_evaluation rational_semisimplicity rational_point_representations
    separating_point_restriction rational_point_separation real_coordinate_conjugation
    forms admissible_schur first_level_form_restriction harish_chandra_radical
    hermitian_signature_positivity invariant_form_uniqueness matrix
    orthogonal_hermitian_restriction rational_isotypic_nondegeneracy
    normalized_principal_series parameter_haar_duality rational_compact_induction
    lorentz_root_space
""".split())


def induction_auxiliaries(catalogue):
    by_key = {r["key"]: r for r in catalogue}
    roots = set(PRINCIPAL) | {"cohom", "bottom", "weakly_good_unitarity", "good_range_reflects_unitarity"}
    induction_terms = ("zuckerman", "cohomolog", "bernstein", "injective_resolution",
                       "pair_resolution", "hard_duality")
    module_prefixes = ("Bernstein", "Zuckerman", "LeftCohomological", "RightCohomological",
                       "Cohomological", "PairHecke", "CompactHecke")
    for row in catalogue:
        key = row["key"]
        if "." not in key and (any(term in key for term in induction_terms) or
                any(module.rsplit(".", 1)[-1].startswith(module_prefixes) for module in row["modules"])):
            roots.add(key)
    # Recursing through the recorded mathematics also finds auxiliary entries
    # with names such as 'relative_projected_boundary' and 'filtered_exactness'.
    owned = set()
    pending = list(roots)
    while pending:
        key = pending.pop()
        if key not in owned and key in by_key and "." not in key:
            owned.add(key)
            pending.extend(by_key[key]["uses"])
    return owned - SHARED - PRINCIPAL.keys()


def direct_paper_uses(rows):
    """Index each supporting result by the paper statements that cite it directly."""
    uses = {}
    for row in rows:
        if "." in row["key"]:
            for key in row["uses"]:
                if "." not in key:
                    uses.setdefault(key, []).append(row["key"])
    return uses


def page_rows(catalogue, induction_hidden=None):
    by_key = {r["key"]: r for r in catalogue}
    if induction_hidden is None:
        induction_hidden = induction_auxiliaries(catalogue)
    paper = {key for key in by_key if "." in key}
    # Theorem 1.1 already displays its defining Lean proposition.
    direct = direct_paper_uses(catalogue).keys() - induction_hidden - {"main_statement"}
    visible = paper | direct | PRINCIPAL.keys()
    hidden = by_key.keys() - visible
    induction_names = {decl for key in induction_hidden | PRINCIPAL.keys() for decl in by_key[key]["declarations"]}
    short_names = {by_key[k]["target"] for k in induction_hidden if by_key[k]["target"]}
    induction_names.update("ClassicalFPP." + name for name in short_names)

    def prose(text):
        # References to an internal step remain readable as mathematical text.
        return re.sub(r"\[([^\]\n]+)\]\(#result-([\w.]+)\)",
                      lambda m: m[1] if m[2] in hidden else m[0], text)

    def nearest_principal(key):
        pending = [key]
        seen = set()
        result = []
        while pending:
            step = pending.pop()
            if step in seen:
                continue
            seen.add(step)
            if step in PRINCIPAL:
                result.append(step)
            elif step in induction_hidden:
                pending.extend(reversed(by_key[step]["uses"]))
        return result

    rows = []
    for original in catalogue:
        key = original["key"]
        if key in hidden:
            continue
        row = original.copy()
        uses = []
        for dep in row["uses"]:
            if dep in visible:
                uses.append(dep)
            elif dep in induction_hidden and key in paper:
                uses.extend(nearest_principal(dep))
        row["uses"] = list(dict.fromkeys(uses))
        row["existing_declarations"] = [s for s in row["existing_declarations"] if s not in induction_names]
        if key in PRINCIPAL:
            if not row["checked"]:
                raise ValueError(f"A principal induction theorem lacks a verified proof: {key}")
            row["title"] = PRINCIPAL[key]
            row["principal_induction"] = True
            row["uses"] = [dep for dep in row["uses"] if dep in PRINCIPAL]
            theorems = re.findall(r"^\*\*Theorem\.\*\*\s*(.*?)"
                                  r"(?=^\*\*Proof\.\*\*|\Z)", row["statement"], re.M | re.S)
            if len(theorems) != 1:
                raise ValueError(f"Expected one principal theorem statement for {key}.")
            row["statement"] = theorems[0].strip()
            sources = dict(row["module_sources"])
            row["principal_proofs"] = [(title, sources["ClassicalFPP." + module])
                                       for title, module in PRINCIPAL_PROOFS[key]]
            row["source_spans"] = [span for span in row["source_spans"]
                                   if not (span[2] or "").lower().endswith(".lean")]
            row.update(plan=[], check="", declarations=[], module_sources=[], target=None)
        else:
            row["declarations"] = [s for s in row["declarations"] if s not in induction_names]
        row["statement"] = prose(row["statement"])
        row["plan"] = [prose(s) for s in row["plan"]]
        row["check"] = prose(row["check"])
        rows.append(row)
    return rows
