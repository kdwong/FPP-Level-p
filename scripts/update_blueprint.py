"""Rebuild the revised paper catalogue from its mathematical entries and the manuscript."""
from collections import defaultdict
import json
import os
from pathlib import Path
import re

import yaml

from revised_framework import FRAMEWORK
from section_three_results import CONDITIONAL_PROOFS, PROOFS as SECTION_THREE_PROOFS
from section_four_results import PROOFS as SECTION_FOUR_PROOFS, SUPPORTING as SECTION_FOUR_SUPPORTING
from section_four_results import CONDITIONAL_PROOFS as SECTION_FOUR_CONDITIONAL_PROOFS
from section_five_results import CONDITIONAL_PROOFS as SECTION_FIVE_CONDITIONAL_PROOFS
from section_five_results import SUPPORTING as SECTION_FIVE_SUPPORTING
from section_five_results import PROOFS as SECTION_FIVE_PROOFS
from section_six_results import SUPPORTING as SECTION_SIX_SUPPORTING
from progress_content import read_catalogue
from progress_visibility import PRINCIPAL, direct_paper_uses, page_rows
from revised_families import FAMILIES

ROOT = Path(__file__).resolve().parents[1]
KNOWLEDGE = ROOT / "docs/knowledge"
PAPER = KNOWLEDGE / "paper"
SECTION_TWO_PROOFS = {
    "2.3": dict(
        modules=["AlgebraicFPP.HCBottomLayer", "AlgebraicFPP.HCTheorem23", "AlgebraicFPP", "SharedGK.FullSignatures",
                 "SharedGK.LeftCorrespondence", "SharedGK.MultiplicitySpaces", "SharedGK.MultiplicityDimension", "SharedGK.LeftMultiplicitySignatures"],
        declarations=[
            "ClassicalFPP.ABPTV.theorem23",
            "ClassicalFPP.theorem23",
            "ClassicalFPP.theorem23_algebraic",
            "ClassicalFPP.theorem23_proper",
            "ClassicalFPP.theorem23_full",
            "ClassicalFPP.theorem23_harishChandra",
            "ClassicalFPP.theorem23_harishChandra_full",
            "ClassicalFPP.theorem23_identity",
            "ClassicalFPP.theorem23_signature",
            "ClassicalFPP.theorem23_left",
            "ClassicalFPP.theorem23_left_signature",
            "ClassicalFPP.theorem23_left_multiplicities",
            "ClassicalFPP.theorem23_multiplicity_signature",
            "ClassicalFPP.theorem23_identity_multiplicities",
            "ClassicalFPP.ABPTV.compact_signature_dimension",
        ],
    ),
}
SECTIONS = (
    "Introduction", "Preliminaries", "The common framework", "The split symplectic group",
    "The quaternionic symplectic group", "Real orthogonal groups", "Genuine spin representations",
    "Quaternionic orthogonal groups", "The remaining real forms of type A",
    "Central coverings and the main theorem",
)
# Opening pages of statements in the accompanying 34-page edition; case entries
# locate the unnumbered proof, which can be on a later page than the section label.
PAGES = {
    1: [2], 2: [3,3,3,4], 3: [4,4,9,9,9,9,10,10,10,10,10,11],
    4: [12,12,13,13,13,14,15,15,15,16], 5: [17,17,18], 6: [20,21,21,22],
    7: [23,24,25,26,27], 8: [29], 9: [31,31], 10: [33,33],
}
CASE_PAGES = {4:16, 5:20, 6:23, 7:27, 8:30, 9:32}
FOUNDATIONS = {
    "1.1":"main_statement cohom compactcase complexinput linearforms lowest_type_existence first_level_form_restriction",
    "2.1":"compact rational_level_def",
    "2.3":"external_bottom_layer_statement bottom cohom",
    "2.4":"external_hermitian_statement",
    "3.1":"external_unitary_statements", "3.2":"external_unitary_statements",
    "3.3":"section_three_proofs",
    "3.4":"weakly_good_def weak_range_core cohom section_three_proofs", "3.5":"weak_range_core section_three_proofs",
    "3.6":"parameter_affine compact_section_evaluation section_three_proofs section_three_modular_normalization section_three_parabolic_normalization",
    "3.7":"section_three_proofs", "3.8":"section_three_proofs", "3.9":"section_three_proofs",
    "3.10":"compact section_three_proofs",
    "3.11":"orthogonal_hermitian_restriction section_three_reordering_specialization section_three_compact_sorting section_three_sorting_specialization section_three_proofs",
    "3.12":"compact image_core langlands_image_algebra matrix deformation_negative_witness first_level_core parameter_affine section_three_proofs section_three_selected_image section_three_local_factors section_three_tensor_transfer section_three_normalized_deformation",
    "4.1":"section_four_proofs",
    "4.2":"symplectic_spectral_gap section_four_proofs section_four_unfolding",
    "4.4":"section_four_proofs section_four_central_contents external_discrete_series_induction",
    "4.7":"section_four_proofs", "4.8":"section_four_proofs", "4.9":"section_four_proofs section_four_plane", "4.10":"section_four_proofs",
    "4.case":"classical_coroot_coordinates symplectic_spectral_gap",
    "5.1":"section_five_proofs", "5.2":"section_five_proofs",
    "5.3":"symplectic_spectral_gap section_five_proofs", "5.case":"section_five_proofs",
    "6.1":"section_six_proofs", "6.2":"section_six_proofs", "6.3":"section_six_proofs",
    "6.4":"section_six_proofs", "6.case":"classical_coroot_coordinates section_six_proofs",
    "7.1":"spin_compact_transition spin_end_algebra", "7.3":"spin_first_plane_bounds",
    "7.4":"spin_genuine_norms spin_inducing_circle", "7.5":"gltransfer", "9.2":"gltransfer", "9.case":"gltransfer",
    "10.1":"central_descent_core cohom", "10.2":"products first_level_core",
}
# Each note records what remains after the indicated existing results are used.
FAMILY_SCOPE = {
    "4.1":"The signed compact parameter is characterized by Euclidean projection onto the closed type C chamber. The content formula, existence, and uniqueness hold for every dominant integral weight, including rank zero, repeated sites, and zero sites.",
    "4.2":"Theorem original_lemma42_all_content_levels proves the directional signature transfer for the actual coarse Levi combining all nonzero content levels, together with the adjacent-content inequality. It constructs the actual tensor factors and fixed complementary compact type, and proves permitted reversal gives a lowest compact type of the same original representation before all sign assumptions, preserving the absolute shifted-site multiset. Only the chosen reversed block requires nonzero paired exponents; unreversed zero exponents remain allowed. The original same-vector determinant-twist correspondence and rational Pieri occurrences are proved. The proof applies Theorem 2.3. It assumes the standard unitary realization and genuine real-form/compact-type/datum identifications, and the supplied unitary reversal theorem; no extra whole-Levi occurrence, minimum, ambient dominance, or ambient positivity hypothesis is introduced.",
    "4.4":"Theorem original_lemma44 applies Theorem 2.3 and proves Lemma44Statement under the stated Salamanca–Riba–Vogan and Langlands classification hypotheses. The central orientation and its integers are chosen before quantifying over representations. Every prescribed irreducible central representation with the stated lowest compact type and real infinitesimal character is a quotient of the actual normalized ordinary induction with exactly s D_2 planes, j sign lines and b trivial lines. The proof retains the same occurring fine character, the same real dominant continuous parameter and the full rational compact action, including disconnected components. Rank zero, no planes, no residual lines and all chamber walls are included. The classification assertions remain explicit hypotheses.",
    "4.5":"The line and mixed-plane decompositions at relative parameter zero and their normalized operators on the closed forward cones follow from the cited commuting algebra, standard integral and Langlands image theorems. The sign argument uses Theorem 2.3 for the proper parabolic, Lemma 4.4, the Salamanca–Riba–Vogan classification hypotheses and the unitary-group results at each positive content.",
    "4.6":"The plateau and content assertions are proved for every dominant integral compact weight, including empty plateaux and empty exterior tails. The proof uses the weight and its maximal upper plateau and does not invoke Lemma 4.4. Lemma 4.4 is needed separately to identify the prescribed inducing representation when these combinatorial assertions are applied to it.",
    "4.7":("Both assertions were checked in Lean, including rank zero. The derivation of the enlarged datum "
           "uses `Lemma44Statement` as an explicit hypothesis. The residual factor is specified by an irreducible "
           r"Harish-Chandra module with a nonzero scalar lowest vector of weight $\det^A$. "
           "The declarations use only `propext`, `Classical.choice`, and `Quot.sound`."),
    "4.8":"Checked relative to the cited holomorphic-series compact-realization and Knapp--Stein characterization. For positive rank, fixed nonzero compact inclusions give the factor $(x-(m+1))/(x+(m+1))$ in the manuscript convention and its meromorphic identity. The rank-zero original principal-series calculation gives the circle case. The characterization, including the induced-action identities and operator existence, remains an explicit axiom; the target factor is proved. The combined build passed with 9763 jobs, and the principal axiom check found no sorryAx.",
    "4.9":"Both orientations $u=x-t$ and $u=x+t$ are checked for every original irreducible plane Harish--Chandra module with least absolute circle weight $k\\geq2$. The inverse-transpose equivalence respects the full $\\mathrm O(2)$ action and is proved without additional external assumptions. The normalized factor is $(u-(k+1)/2)/(u+(k+1)/2)$. The cited Knapp--Stein existence and normalization characterization remains one explicit axiom. The combined build and principal axiom checks passed.",
    "4.10":"The initial representation is an irreducible quotient of the enlarged standard module in dominant order with the specified lowest compact type. Such a quotient exists when the type is lowest in the standard module. The same quotient family admits the prescribed normalized operators for every compatible order on the closed ray. Multiplicity one determines each quotient up to unique isomorphism over its standard module. Transfer to the ambient module uses the stated product and bottom-layer identifications.",
    "4.case":"The proof identifies the line characters of the selected ordinary quotient, constructs the enlarged induction and transfers the two signs in both orientations. The cited general results on classification, induction and intertwining operators and the signature refinements of Theorems 3.1 and 3.2 remain hypotheses.",
    "5.1":"Theorem original_lemma51_all_ranks proves the actual content projection and lower bound and constructs the selected Siegel representation and a nondegenerate invariant form before all signature contexts, directions and permitted reversals. The full nilradical determinant twist is identified with the native unitary determinant power, including both Lie action and rational compact coaction. Directional witnesses above content one give indefiniteness on the first noncompact level of the same original representation. Permitted reversal preserves shifted sites, recovers nonnegative dominant rows, and gives a lowest type of the same selected module and original ambient representation. Tied minima and empty rows are included; total rank zero is vacuous. The deduction reuses the Section 4 tensor highest-vector, bottom-layer signature and actual unitary reversal results. It applies Theorem 2.3 and assumes the standard unitary signature context with its actual real conjugation and compact-type identification, and the supplied unitary reversal theorem, as in Section 4.2. No product factorization, central character, reverse minimum, or unproved representation comparison is added as a hypothesis.",
    "5.2":"Theorem original_proposition52 proves the displayed residual datum for the original dominant rows. The retained sites form complete content blocks and contain every site of content at most one; their first row is zero, their ranks are (a,s), and every retained line degree is at most 2m+1. The actual noncompact determinant shift vanishes on the retained Cartan span; without exterior sites the radical is zero. The theorem constructs one original compact type of highest weight (0^a|lambda) before all real exponents and proves lowestness and multiplicity one for every exponent, including empty factors. The standard module is the actual normalized ordinary induction. Its identification with the prescribed tensor of symmetric powers and reduced-norm characters is supplied by the accepted coefficient isomorphism, the full original Lie and compact coordinate identities, the native degree-compensation identity, and the defining real Levi product equivalence. The accepted Cartan parameter-shift identity gives the stated coordinate dictionary. The proof reuses the Section 4 Frobenius reciprocity, tensor highest-vector and compact norm results. The principal theorem and the compact-type existence theorem passed their source and first type/axiom examinations with propext, Classical.choice and Quot.sound only. No compact-type witness, degree bound, or representation comparison is added as a hypothesis.",
    "5.3":"Proposition 5.2 supplies a single lowest compact type of multiplicity one on the entire ray. The proof constructs the selected irreducible family, proves constancy of the multiplicity of the detecting type and obtains opposite signs at the initial parameter. It also proves dominance and occurrence of the shifted ambient type. The only cited axiom in this construction is ClassicalFPP.SectionFive.quaternionicOrdinary_normalized_knappStein_family. The first-level conclusion for a given representation uses Theorem 2.3 and the identification of the retained factor at the initial parameter, expressed by HasRetainedFactor.",
    "5.case":"The conclusion holds for either order of the compact rows. The proof uses the cited results on fine parameters, unitary representations, direct products, cohomological induction and normalized intertwining operators. It derives the signed coordinates, the boundary estimates, the common normalization of the forms and the two compact types on the retained factor.",
    "6.1":"The shifted-site chamber projection, uniqueness, both type D terminal cases, common unitary shift, and strict compact-boundary inequalities are proved. The positive roots, half-sums and chamber conditions are now derived from the actual type B and D split matrix Cartans under the nondegenerate Killing-form hypothesis. For nonempty compact rank, the contents give the root-chamber projection in all parity cases, including the common half-integral translation and the odd-odd zero coordinate. The root-free type D chambers in ranks zero and one and type B chamber in rank zero have zero half-sum and identity projection. Realification identifies both the Lie algebra and group centralizers of a positive weighted rotation with products of unitary signature factors on the distinct positive levels. The group centralizers have real determinant one for nondegenerate defining forms. The full matrix centralizer is now the product of its zero-space orthogonal factor and all positive unitary factors, at both Lie algebra and group level. Its special orthogonal subgroup is the product of the special orthogonal zero factor and the same unitary factors. An explicit simultaneous coordinate bijection identifies the original two signature rows with this decomposition, including unpaired real coordinates and zero planes. The actual coroot functionals are derived from the finite root sets. Positive invariant forms give the same chamber projections in every rank, including the two independent irreducible scalings in rank-two type D. For nonempty compact rank, the contents in every parity are now projections for arbitrary positive invariant forms on the actual matrix Cartan weight spaces, with positivity defined by actual root evaluations; the root-free cases are treated separately. The standard compact Cartan is now constructed inside the original signature algebra and proved Cartan, including toral rows. Its plane coordinates and coordinate dual basis are constructed, its actual compact roots and closed row half-sums are proved, and a canonical regular positive element realizes the standard positive system. For the original datum with these explicit standard choices, the actual shifted compact weight now has exactly the manuscript site coordinates, without an integrality hypothesis. The original full Cartan is now identified as the abelian centralizer of the compact plane diagonals. Its plane and unpaired coordinates, normalized dual basis, actual compact inclusion and theta-average projection are proved. Compact weights extend by zero on the additional odd-odd coordinate. Every full root has nonzero compact restriction, so the original positivity and regularity conditions apply to all full roots. The actual full-root set is now identified in every parity in the normalized original full dual basis, including the odd-odd additional pair and its zero compact restriction. The actual original full and restricted positive half-sums are now computed in every parity using the original positive element and ordered signed coordinates. The additional odd-odd full half-sum coefficient is zero. The original real compact weights are now exactly the real coordinate vectors. Their coordinate form is symmetric positive definite and agrees with the real part of the actual full invariant form on extended weights. Compact basis weights extend to the plane full basis, and the actual full positive half-sum is the extension of its compact restriction. The actual complex coroot functionals and invariant Gram identities are now derived. The original compact coordinate form is a positive scalar coordinate form outside even-even full rank two; that exceptional form has two independent positive components. Finite coordinate-chamber projections transfer to the actual form in both cases. The actual restricted-root sets and original positive chambers are now identified in compatible signed coordinates. Coordinate projections are equivalent to projections in the original compact-weight space, with full-root multiplicities retained in the half-sum; the metric comparison also holds in signed coordinates. The original shifted sites and multiplicity-weighted half-sum are expressed in one signed compact ordering. Reversal of the final type-D coordinate preserves the positive-long-root set and half-sum, and the metric comparison covers both independent rank-two components. The original lambda_a content formula is now proved in every parity and compact rank, with a common nonnegative real row translation, including the genuine half-integral case. Actual nilradical traces now give the original positive-plane noncompact shifts and prescribed Levi lowest-weight coordinates. The unitary nilradical is identified by positive adjoint eigenspaces, its trace is computed, and the common orthogonal-to-unitary translation is proved in the original compact dual basis. The original nilradical half-sum now vanishes on split Levi directions. The positive unitary split torus is constructed in the prescribed basis, determinant powers are trivial there, and the actual determinant twist preserves infinitesimal split actions. Real rotation-centralizer elements are placed in the original Levi, with zero half-trace on symmetric elements. The standard compact unitary coordinate algebra, defining rational representation, algebraic pair, faithful real-point image and determinant pair characters are constructed. The original full complex Lie action already preserves real conjugation, Hermitian invariance and half-trace vanishing. Restriction of the original selected compact coaction, its selected unitary factor and the actual spin-cover comparison remain open.",
    "6.2":"The exact terminal-zero formula, the unique mixed-parity positive terminal exception of content one half, and the mixed-parity zero-interface inequality, including tied endpoints, are proved. Actual orthogonal vector-tensor occurrence, the prescribed boundary directions, and bottom-layer transfer remain open.",
    "6.3":"The retained rank and dimension bounds, original residual site decomposition, dominant compact row of the stated shape, plane-degree bounds, and line-count identities are proved. Each retained second-row raw content is (k-1)/2 for its original compact coordinate k; a positive coordinate is paired with an actual first-row zero-string site of the same raw content, in every parity. The paired positions and their bounds are explicit. The actual unmatched original sites, in increasing order, have contents σ/2, σ/2+1, ..., d/2-1. Every retained content is at most d/2 and is strictly below every exterior content, including the exceptional exterior site. The retained sites are complete content blocks and include the entire content-zero block. In paired orthogonal matrix coordinates, the noncompact nilradical is identified with the strictly positive adjoint eigenspaces intersected with the noncompact eigenspace; its determinant weight vanishes on every residual Cartan diagonal, by reflection and trace invariance. The actual rational differential is the ambient bracket action. A compatible ambient orthogonal Lie equivalence constructs the noncompact-radical coordinate equivalence and identifies this trace with the original bottom-layer shift. An explicit paired basis and Cartan-compatible Lie equivalence from the signature matrix orthogonal algebra are constructed in every parity. The canonical complexification of the real signature algebra and its compact rotation grading are constructed. For the explicit cutoff grading, the actual rational bottom-layer determinant weight vanishes on the complex span of the retained compact Cartan directions. Zero grading has zero noncompact nilradical. For the actual determinant-one sign group on the real axes, the exterior character space has multiplicity one below middle degree. At middle degree, it consists of the two complementary tensors, and each Hodge eigenspace has character multiplicity one. The maximal grading eigenspace of an irreducible orthogonal module is irreducible under the actual grading centralizer, including singular gradings. Every diagonal constant on grading levels acts there by its highest-vector eigenvalue; in particular the isolated nonzero plane coordinates are fixed. When every nonzero grading level is isolated, the same eigenspace is irreducible for the actual residual orthogonal algebra on the zero coordinates. Restriction of matrix entries identifies this residual algebra with the paired orthogonal matrix algebra on the zero index subset, with inverse given by extension by zero. The residual Cartan and positive-root actions preserve the literal original highest-weight coordinates on the zero subset. A comparison theorem embeds an irreducible orthogonal Lie module into a smooth finite-dimensional representation of a compact connected group when the highest-weight characters agree, both positive-root actions vanish, and the target Cartan weight line is unique. Finite paired coordinate systems of equal cardinality with injective antisymmetric heights admit an order-preserving equivalence commuting with their opposite-coordinate involutions. Identification of the exterior spaces with the full harmonic-Schur inducing fibre, realization of the original Harish-Chandra module on the signature Cartan pair with this cutoff parabolic, and identification of the inducing representations and lowestness remain open.",
    "6.4":"Actual exterior contraction and multiplication give nonzero tensors and annihilate the complementary tensor as required; independent axes prevent cancellation. Numerical local-degree bounds, strict inequalities along the entire ray, the sphere multiplier derivative, and sphere scalar regularity are proved. Harmonic-Schur projections, actual local compact restrictions, normalized intertwining operators, Hermiticity of the selected family, and ambient bottom-layer transfer remain open.",
    "6.case":"The residual spectrum gives a nonempty set of moving lines once the plane endpoints are low; the fixed-string, ordinary-gap, and numerical terminal alternatives are proved. Their identification with the original infinitesimal character, the proper good-range alternative, the unitary exclusions, and the representation-theoretic assertions of Proposition 6.4 remain open.",
    "7.1":"The conditional Clifford transition computations require identification with the normalized intertwiner on the actual inducing fiber. Preserve the selected tempered datum along the whole ray, including the odd split terminal case with a zero coordinate.",
    "7.2":"Treat the positive unitary chains, terminal alternatives and exceptional genuine data in the indicated order.",
    "7.3":"Identify the half-integral lowest and detecting weights on the same spin Levi with its prescribed orientation.",
    "7.4":"Existing spin norm identities supply local estimates. The compact branching list and normalization of the actual exchanges must also be identified.",
    "7.5":"Verify the two inequivalent orientations and their preservation by the normalized plane interchange at equality.",
    "7.case":"Check all sorting operators on the selected orientation, the nonzero Clifford projection and the dominant ambient first-level type.",
    "8.1":"Check both allowed signs, the constant on every local end, and the identification of the minimal constituent.",
    "8.case":"Check the compact character descends to the chosen form and the boundary inequalities put the witness in the ambient tensor product.",
    "9.1":"Construct the spherical quotient on the specified ray and identify the normalized long operator on its compact multiplicity spaces before applying the signature argument.",
    "9.2":"Track the detecting compact type through induction and restriction with the relevant real or quaternionic character.",
    "9.case":"In even real dimension the detecting vector must belong to the prescribed orientation after restriction to the positive-determinant subgroup.",
    "10.1":"The abstract descent lemmas apply once central action on cohomological induction and descent of the irreducible inducing datum have been identified, including on a weakly good wall.",
    "10.2":"Identify the factorization of the representations, of their normalized forms and of their lowest types, and tensor the excluded realization with the other factors.",
}

# Numbered references in the exposition have been identified against the revised
# manuscript.  This list governs hyperlinks only; the direct proof prerequisites
# remain the explicit "uses" of each result.
MANUSCRIPT_MENTIONS = {
    "1.1": "2.1 2.2 10.1", "2.2": "2.1", "3.3": "2.2 3.2", "3.5": "2.2 3.1", "3.12": "2.3 3.11",
    "4.2": "2.3", "4.4": "2.3 4.1 4.2 4.3", "4.5": "4.4 3.12", "4.6": "4.1 4.4", "4.7": "4.1 4.4 4.6",
    "4.8": "3.7", "4.9": "3.7", "4.10": "4.1 4.4 4.6 3.12", "4.case": "4.3 4.5 4.10",
    "5.1": "3.2", "5.3": "5.2 3.12", "5.case": "2.3 3.1 3.2 3.3 3.4 5.1 5.2 5.3",
    "6.2": "3.2", "6.4": "6.3 3.12", "6.case": "3.4 6.4", "7.1": "3.12", "7.2": "7.1",
    "7.3": "7.2", "7.case": "7.3 7.4 3.12", "8.case": "8.1", "9.case": "9.1 9.2",
}

# These locators belong to the authors named in the exposition. In particular
# Wong's Proposition 5.3 and Davis--Mason-Brown's Lemma 2.4 have manuscript
# namesakes with different statements.
WONG = "https://arxiv.org/abs/2210.08684"
LITERATURE_MENTIONS = {
    "2.3": {
        "Salamanca-Riba–Vogan, Propositions 2.8, 2.12 and Theorem 2.13":
            "https://annals.math.princeton.edu/articles/13040",
        "Knapp–Vogan, Corollary 11.228": "https://www.math.stonybrook.edu/~aknapp/books/kv.html",
        "Wong, Theorems 2.1 and 2.7": WONG,
    },
    "2.4": {"Davis–Mason-Brown, Lemma 2.4,": "https://arxiv.org/abs/2411.01372"},
    "3.1": {"Wong, Theorems 5.2 and 5.8, formulas (5.3)–(5.4), and Example 4.9": WONG},
    "3.2": {"Wong, Proposition 4.12, Proposition 5.3 and Theorems 5.2 and 5.8": WONG},
}


def staged_reference_links(key, text, records):
    """Annotate only the exact manuscript and published-source references."""
    links = {s: f"[{s.rstrip(',')}]({url})" for s, url in LITERATURE_MENTIONS.get(key, {}).items()}
    for other in MANUSCRIPT_MENTIONS.get(key, "").split():
        kind = records[other]["kind"]
        label = f"{'Theorem' if kind == 'External theorem' else kind} {other}"
        # Lemma 4.6 uses the notation of Lemma 4.4, independently of its classification assertion.
        if key == "4.6" and other == "4.4":
            links[label] = f"[{label}](../../paper/04.md#result-4-4)"
        else:
            links[label] = f"[[node:{node(other)}|{label}]]"
    if not links:
        return text
    alternatives = "|".join(map(re.escape, sorted(links, key=len, reverse=True)))
    return re.sub(r"\b(?:" + alternatives + r")(?!\w|\.\d)", lambda m: links[m[0]], text)


def node(key):
    return "classical_fpp." + ("result_" + key.replace(".", "_") if "." in key else key)


def chapter(key):
    return PAPER / f"{int(key.split('.')[0]):02}.md"


def link(source, target):
    return Path(os.path.relpath(target, source.parent)).as_posix()


def write(path, value):
    path.parent.mkdir(exist_ok=True, parents=True)
    if not path.exists() or path.read_text(encoding="utf-8") != value:
        path.write_text(value, encoding="utf-8", newline="\n")


def frontmatter(metadata):
    return "---\n" + yaml.safe_dump(metadata, allow_unicode=True, sort_keys=False, width=105) + "---\n\n"


def index_foundations():
    catalogue, _, _ = read_catalogue(ROOT)
    rows = page_rows(catalogue)
    by_key = {row["key"]: row for row in rows}
    sections = ["# Supporting results used in the proof", "", "| Supporting result | Used in |",
                "| --- | --- |"]
    for key, uses in direct_paper_uses(rows).items():
        if key in PRINCIPAL:
            continue
        row = by_key[key]
        path = link(KNOWLEDGE / "foundations.md", ROOT / row["node_source"])
        refs = []
        for use in uses:
            label = "Section " + use.partition(".")[0] if use.endswith(".case") else use
            refs.append(f"[{label}](paper/{chapter(use).name}#result-{use.replace('.', '-')})")
        sections.append(f"| [{row['title']}]({path}) | {', '.join(refs)} |")
    sections.extend(["", "## Principal theorems of cohomological induction", ""])
    for key, title in PRINCIPAL.items():
        path = link(KNOWLEDGE / "foundations.md", ROOT / by_key[key]["node_source"])
        sections.append(f"- [{title}]({path})")
    write(KNOWLEDGE / "foundations.md", "\n".join(sections) + "\n")


def render():
    records = {r["key"]: r for r in [*FRAMEWORK, *FAMILIES]}
    foundation_paths = {p.stem:p for tree in ["nodes","staged"]
                        for p in (KNOWLEDGE / tree / "ClassicalFPP.Foundations").glob("*.md")}
    source = (ROOT / "paper/FPP_Classical_Revised.tex").read_text(encoding="utf-8")
    lines = source.splitlines()
    groups = defaultdict(list)
    # Conditions and their citations are edited in the paper register.
    previous = json.loads((PAPER / "status.json").read_text(encoding="utf-8"))
    status = {}
    for key, r in records.items():
        sec, number = key.split(".")
        s = int(sec)
        topic = f"ClassicalFPP.Section{s:02}"
        definition = r.get("definition")
        formal_proof = SECTION_TWO_PROOFS.get(key) or SECTION_THREE_PROOFS.get(key) or SECTION_FOUR_PROOFS.get(key) or SECTION_FIVE_PROOFS.get(key)
        accepted = definition or key in SECTION_TWO_PROOFS or (key in SECTION_FOUR_PROOFS and key not in SECTION_FOUR_CONDITIONAL_PROOFS)
        fpath = KNOWLEDGE / ("nodes" if accepted else "staged") / topic / (node(key).split(".")[1] + ".md")
        label_line = next(i for i,t in enumerate(lines,1) if r"\label{"+r["label"]+"}" in t)
        if number == "case":
            label_line = next(i for i in range(label_line,len(lines)+1)
                              if lines[i-1].startswith(r"\begin{proof}[Proof of Theorem"))
        page = CASE_PAGES[s] if number == "case" else PAGES[s][int(number)-1]
        display = r["kind"] if number != "case" else "Conclusion"
        name = f'{display} {key} — {r["title"]}'
        pp = "pp. 2, 33" if key == "1.1" else f"p. {page}"
        locator = f"{pp}, " + (f"conclusion of Section {sec}" if number == "case" else f"{display} {key}")
        if r["kind"].lower() in ("family conclusion","external theorem"):
            kind = "theorem"
        else:
            kind = {"hypothesis":"definition", "remark":"lemma", "corollary":"theorem"}.get(r["kind"].lower(),r["kind"].lower())
        foundations = FOUNDATIONS.get(key,"").split()
        uses = [*r["uses"], *foundations]
        for dep in r["uses"]:
            if dep not in records:
                raise ValueError(f"{key} refers to absent entry {dep}")
        for dep in foundations:
            if dep not in foundation_paths:
                raise ValueError(f"{key} refers to absent foundation {dep}")
        scope = r.get("scope") or FAMILY_SCOPE.get(key, "")
        meta = dict(id=node(key), title=name, kind=kind, status="staged", primary_topic=topic,
                    topics=[topic], uses=[node(d) for d in uses],
                    source={"spans":[dict(artifact="classical-fpp-revised", locator=locator)]})
        if key == "2.3":
            meta["source"]["spans"] = [dict(artifact="classical-fpp-70", locator="pp. 3–4, §§2.1–2.2, Theorem 2.3 and equation (1)")]
        if scope:
            meta["generality"] = dict(reviewed=True,
                                     prompt="Which hypotheses and identifications are required?",
                                     verdict=scope)
        plan = "\n".join(f"{i}. {t}" for i,t in enumerate(r["plan"],1))
        if definition:
            module, declaration = definition
            meta.update(status="formalized", lean=dict(repository="fpp", modules=[module], declarations=[declaration]),
                        verification=dict(definition="accepted", proof="not_applicable", alignment="aligned"))
        if formal_proof:
            meta.update(status="staged" if key in SECTION_FOUR_CONDITIONAL_PROOFS | SECTION_FIVE_CONDITIONAL_PROOFS else "proved",
                        lean=dict(repository="fpp", **formal_proof),
                        verification=dict(statement="accepted", proof="accepted",
                                          alignment="pending" if key in CONDITIONAL_PROOFS | SECTION_FOUR_CONDITIONAL_PROOFS | SECTION_FIVE_CONDITIONAL_PROOFS else "aligned"))
            plan += r" $\square$"
        if r["kind"] == "Hypothesis" and definition:
            module, declaration = definition
            lean_source = (ROOT / "lean" / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
            name_pattern = re.escape(declaration.rsplit(".", 1)[-1])
            lean_def = re.search(rf"^def (?:[\w.]+\.)?{name_pattern}\b.*?(?=\n\n|\Z)", lean_source, re.M | re.S)
            if not lean_def:
                raise ValueError(f"Missing declaration {declaration} in {module}")
            body = f'**Hypothesis.** {r["statement"]}\n\n**Lean statement.**\n\n~~~lean\n{lean_def[0]}\n~~~\n\n'
        else:
            construction, scope_heading = (("Proof", "Scope") if formal_proof else
                                           ("Construction", "Scope") if definition else
                                           ("Proof plan", "Verification required"))
            opening = " " + r["opening"] if r.get("opening") else ""
            body = f'**Statement.** {r["statement"]}\n\n**{construction}.**{opening}\n\n{plan}'
            if scope:
                body += f'\n\n**{scope_heading}.** {scope}'
            body += "\n\n"
        reuse = (*r["reuse"], *SECTION_FOUR_SUPPORTING.get(key, ()),
                 *SECTION_FIVE_SUPPORTING.get(key, ()), *SECTION_SIX_SUPPORTING.get(key, ()))
        if reuse:
            body += "**Existing declarations.** " + ", ".join(f"\x60{d}\x60" for d in reuse) + ".\n\n"
        def title(d):
            if d in records:
                return "conclusion of Section "+d.split(".")[0] if d.endswith(".case") else records[d]["kind"]+" "+d
            header = foundation_paths[d].read_text(encoding="utf-8").split("---\n",2)[1]
            return yaml.safe_load(header)["title"]
        def refs(path, internal):
            if not uses:
                return ""
            def one(d):
                if internal:
                    return f"[[node:{node(d)}|{title(d)}]]"
                to = chapter(d) if d in records else foundation_paths[d]
                frag = "#result-"+d.replace(".","-") if d in records else ""
                return f"[{title(d)}]({link(path,to)}{frag})"
            return "**Direct dependencies.** " + ", ".join(one(d) for d in uses) + ".\n\n"
        target_line = ("Proposed declaration · `ClassicalFPP.firstLevel_indefinite_of_outsideFPP`.\n\n"
                       if key == "1.1" else "")
        paper_tex = ROOT / "paper/FPP_Classical_Revised.tex"
        def cite(path):
            return f"[Paper, {pp}]({link(path,paper_tex.with_suffix('.pdf'))}#page={page}) · [TeX source, line {label_line}]({link(path,paper_tex)}#L{label_line}).\n"
        exposition = staged_reference_links(key, f"# {r['title']}\n\n" + body, records)
        write(fpath,frontmatter(meta)+exposition+refs(fpath,True)+target_line+cite(fpath))
        sig = ""
        if key=="1.1":
            lean = (ROOT / "lean/ClassicalFPP/MainStatement.lean").read_text(encoding="utf-8")
            definition = lean[lean.index("def FirstLevelIndefinitenessStatement"):lean.rindex("end ClassicalFPP")].strip()
            sig = "### Checked Lean proposition\n\n~~~lean\n"+definition+"\n~~~\n\n"
        groups[s].append(f'<a id="result-{key.replace(".","-")}"></a>\n\n## {name}\n\n'+body+refs(chapter(key),False)+sig+target_line+cite(chapter(key)))
        admissions = (["langlands-image","abptv-intertwiner-factorization"] if key in ("3.12","9.1") else
                      ["split-unitary-commutant", "split-standard-integrals", "langlands-image"] if key == "4.5" else
                      ["split-unitary-commutant", "split-standard-integrals", "langlands-image",
                       "split-compact-restriction", "relative-lowest-normalization"] if key in ("4.10", "4.case") else
                      ["knapp-stein-holomorphic-end"] if key == "4.8" else
                      ["knapp-stein-plane-exchange"] if key == "4.9" else
                      ["quaternionic-normalized-intertwiners"] if key in ("5.3", "5.case") else [])
        coverage = "proved" if formal_proof else "definition-checked" if definition else r["coverage"]
        if key in CONDITIONAL_PROOFS | SECTION_FOUR_CONDITIONAL_PROOFS | SECTION_FIVE_CONDITIONAL_PROOFS:
            coverage = "conditional-proof"
        status_entry = dict(coverage="unformalized" if coverage == "not-formalized" else coverage,
                            nodes=[node(key)], depends_on=r["uses"],
                            foundation_nodes=[node(d) for d in foundations], admissions=admissions)
        if scope:
            status_entry["note"] = scope
        if coverage == "conditional-proof":
            status_entry["conditions"] = previous[key]["conditions"]
        status[key] = status_entry
        if r.get("statement_alignment"):
            status[key]["statement_alignment"] = r["statement_alignment"]
    for s, entries in groups.items():
        hdr = f"# Section {s}. {SECTIONS[s-1]}\n\n[Contents](../topics.md) · [External results](admissions.md)\n\n"
        write(PAPER/f"{s:02}.md",hdr+"\n".join(entries))
    write(PAPER/"status.json",json.dumps(status,ensure_ascii=False,indent=2)+"\n")
    index_foundations()


if __name__ == "__main__":
    render()
