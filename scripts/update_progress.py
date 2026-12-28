"""Build the FPP offline report from the paper chapters and their supporting entries."""

import argparse
import re
from datetime import datetime, timedelta, timezone
from html import escape
import json
from pathlib import Path
from urllib.parse import quote

from progress_content import STATUS_LABELS as LABELS, mathml_cache, read_catalogue, result_status as state, rich
from progress_graph import GRAPH_CSS, render_dependency_graph
from progress_visibility import PRINCIPAL, direct_paper_uses, induction_auxiliaries, page_rows


ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
def anchor(key):
    prefix = "paper-result-" if "." in key else "foundation-"
    return prefix + key.lower().replace(".", "-").replace("_", "-")


def section(key):
    return key.split(".", 1)[0] if "." in key else "foundations"


def label(row):
    if row["key"].endswith(".case"):
        return f'Section {section(row["key"])} conclusion'
    if "." in row["key"]:
        return f'{row["kind"]} {row["key"]}'
    return row["title"]


def source_link(path, text):
    url = quote(str(path).replace("\\", "/"), safe="/._-#=:")
    return f'<a href="{escape(url, quote=True)}">{escape(text)}</a>'


def entry_link(row):
    status = state(row)
    return (f'<a class="dependency dependency-{status}" href="#{anchor(row["key"])}" '
            f'title="{escape(LABELS[status])}">{escape(label(row))}</a>')


def paper_uses(keys, by_key):
    if not keys:
        return ""
    links = " · ".join(f'<a href="#{anchor(k)}">{escape(label(by_key[k]))}</a>' for k in keys)
    return f'<p class="support-uses"><span>Used in</span> {links}</p>'


def result_entry(row, by_key, cache, signature, cited_by=()):
    key = row["key"]
    numbered = "." in key
    status = state(row)
    ident = anchor(key)
    note = f'details-{ident}'
    visible = [by_key[k] for k in row["uses"] if not numbered or "." in k]
    heading = "Dependencies in the paper" if numbered else "Prerequisites"
    dependencies = " · ".join(entry_link(r) for r in visible)
    prerequisite_line = (f'<p class="dependencies"><strong>{heading}</strong> {dependencies}</p>'
                         if dependencies else "")
    meta = (f'data-paper-result="{escape(key)}" data-paper-status="{status}"' if numbered else
            f'data-foundation="{escape(key)}" data-foundation-status="{status}"')
    title = f'<div class="result-title">{rich(row["title"], cache)}</div>' if numbered else ""
    notes = [
        f'<p class="math-text"><strong>Statement.</strong> {rich(row["statement"], cache)}</p>',
    ]
    if row.get("lean_hypothesis"):
        notes = [f'<p class="math-text"><strong>Hypothesis.</strong> {rich(row["statement"], cache)}</p>',
                 f'<pre><code>{escape(row["lean_hypothesis"])}</code></pre>']
    elif row.get("principal_induction"):
        paragraphs = re.split(r"\n\s*\n", row["statement"])
        notes = [f'<p class="math-text">{"<strong>Theorem.</strong> " if i == 0 else ""}'
                 f'{rich(paragraph, cache)}</p>' for i, paragraph in enumerate(paragraphs)]
        if key == "normalized_hermitian_factorization":
            notes.append('<p>The signature comparison in <a href="#paper-result-2-3">Theorem 2.3</a> '
                         'uses a single normalization for all the indicated compact types. Both indices compare already on the intersection with the bottom-layer image.</p>')
    elif row.get("formal_exposition"):
        notes = ["".join(f'<p class="math-text">{rich(paragraph, cache)}</p>'
                         for paragraph in re.split(r"\n\s*\n", row["statement"]) if paragraph.strip())]
    if numbered and row["checked"] and row["coverage"] == "proved" and row["check"]:
        notes.append(f'<p class="math-text"><strong>Scope.</strong> {rich(row["check"], cache)}</p>')
    if key == "2.3":
        if row["checked"]:
            notes.append('<p>The left derived statement is '
                         '<a href="lean/AlgebraicFPP.lean"><code>ClassicalFPP.theorem23_left_multiplicities</code></a>. '
                         'The two inequalities of equation (1) on compact multiplicity spaces are stated in '
                         '<a href="lean/AlgebraicFPP.lean"><code>ClassicalFPP.theorem23_multiplicity_signature</code></a>. '
                         'One normalization of the inducing form applies to all the indicated shifts. '
                         'For the full parabolic, '
                         '<a href="lean/SharedGK/MultiplicitySpaces.lean"><code>ClassicalFPP.theorem23_identity_multiplicities</code></a> '
                         'identifies the two multiplicity forms and their positive and negative indices.</p>')
        notes.append('<p><strong>References.</strong> Salamanca-Riba and Vogan, Propositions 2.8, 2.12 '
                     'and Theorem 2.13, Knapp and Vogan, Corollary 11.228, and Wong, Theorems 2.1 and 2.7. '
                     '<a href="paper/FPP_Classical_Revised.tex#L180">References in the earlier edition</a></p>')
    if key == "2.4":
        notes.append('<p><strong>Reference.</strong> Davis and Mason-Brown, '
                     '<em>The FPP conjecture for real reductive groups</em>, Lemma 2.4. '
                     '<a href="paper/FPP_Classical_Revised.tex#L189">Reference in the paper</a></p>')
    if key in {"4.2", "5.1"}:
        notes.append('<p>The bottom-layer comparison is supplied by '
                     '<a href="#paper-result-2-3">Theorem 2.3</a>. The reversal criterion is proved '
                     'in <a href="#paper-result-3-1">Theorem 3.1</a> under its stated hypotheses.</p>')
    if key == "4.4" and row["checked"]:
        notes.append('<p><strong>Proved declaration.</strong> '
                     '<a href="lean/ClassicalFPP/SectionFourLemma44Theorem.lean">'
                     '<code>ClassicalFPP.SectionFour.original_lemma44</code></a>. '
                     '<a href="docs/knowledge/lemma44-statement.md">Complete statement and hypotheses</a>.</p>')
    if row["checked"] and row.get("unproved_dependencies"):
        missing = " · ".join(entry_link(by_key[k]) for k in row["unproved_dependencies"])
        notes.append(f'<p class="proof-gaps"><strong>Unproved prerequisites in the paper</strong> {missing}</p>')
    if row["checked"] and row["coverage"] == "conditional-proof":
        if not row["conditions"]:
            raise ValueError(f"Missing conditions for {key}")
        for kind, heading in (("gap", "Steps in the manuscript proof still assumed in Lean"),
                              ("hypothesis", "Hypotheses in the manuscript"),
                              ("dependency", "Results used from this paper"),
                              ("application", "Hypotheses of the lemma and their use"),
                              ("external", "External results assumed")):
            items = []
            for c in row["conditions"]:
                if c["kind"] != kind:
                    continue
                title_text = escape(c["title"])
                if kind == "dependency":
                    title_text = f'<a href="#{anchor(c["key"])}">{title_text}</a>'
                items.append(f'<li><b>{title_text}.</b> {rich(c["statement"], cache)} '
                             f'<small>{rich(c["references"], cache)}</small></li>')
            if items:
                if kind == "application":
                    notes.append(f'<details class="theorem-premises"><summary>{heading}</summary><ul>'
                                 + "".join(items) + "</ul></details>")
                elif kind == "gap":
                    notes.append(f'<div class="proof-gaps"><strong>{heading}</strong><ul>'
                                 + "".join(items) + "</ul></div>")
                else:
                    notes.append(f'<div class="condition-block"><strong>{heading}</strong><ul>'
                                 + "".join(items) + "</ul></div>")
    if key == "1.1" and not row["checked"]:
        signature_heading = "Checked Lean proposition" if row.get("statement_checked") else "Proposed Lean statement"
        notes.append(f"<p><strong>{signature_heading}</strong></p><pre><code>{escape(signature)}</code></pre>")
    if not row["checked"] and row["target"]:
        notes.append(f'<p><strong>Proposed Lean declaration</strong> <code>ClassicalFPP.{escape(row["target"])}</code></p>')
    sources = [source_link(row["node_source"], "Blueprint entry")]
    if row.get("verification_report"):
        sources.append(source_link(row["verification_report"], "Lean verification and assumptions"))
    for proof_title, href in row.get("principal_proofs", []):
        sources.append(source_link(href, proof_title))
    if numbered:
        sources.insert(0, source_link(row["source"], "Paper chapter"))
    for module, href in row["module_sources"]:
        sources.append(source_link(href, module+".lean"))
    for edition, locator, href in row["source_spans"]:
        reference = f"{edition}, {locator}"
        sources.append(source_link(href, reference) if href else escape(reference))
    notes.append('<ul class="source-list">'+"".join(f"<li>{link}</li>" for link in sources)+"</ul>")
    principal = row.get("principal_induction")
    disclosure = ("Statement, assumptions and sources" if row.get("conditions") or
                  (row["checked"] and row.get("unproved_dependencies")) else "Statement and sources")
    return (f'<li id="{ident}" {meta} data-entry-key="{escape(key)}">'
            f'<span id="result-{escape(key)}" class="previous-anchor" aria-hidden="true"></span>'
            f'<div class="result-heading"><a class="result-name" href="#{note}">{escape(label(row))}</a> '
            f'<span class="paper-badge paper-status-{status}">{LABELS[status]}</span></div>{title}'
            f'{prerequisite_line}{paper_uses(cited_by, by_key)}'
            f'<details id="{note}" class="result-notes"{" open" if principal else ""}><summary>{disclosure}</summary>'
            +"\n".join(notes)+"</details></li>")


def supporting_entry(row, uses, by_key, cache, root):
    key = row["key"]
    ident = anchor(key)
    status = state(row)
    text = row["statement"]
    if row["formal_exposition"]:
        statements = re.findall(r"^(\*\*(?:Statement|Proposition|Theorem|Lemma|Corollary)"
                                r"(?: \d+(?:\.\d+)*)?(?: \([^\n]*?\))?\.\*\*\s*.*?)"
                                r"(?=^\*\*Proof\.\*\*)", text, re.M | re.S)
        text = "\n\n".join(statements)
    paragraphs = "".join(f'<p class="math-text">{rich(p, cache)}</p>' for p in re.split(r"\n\s*\n", text)
                         if p.strip())
    sources = [source_link(row["node_source"], "Statement and proof" if row["checked"] else "Proof obligation")]
    if row["checked"]:
        name = "ClassicalFPP." + row["target"]
        short = re.escape(name.rsplit(".", 1)[-1])
        declaration = re.compile(r"(?:^|\s)(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+"
                                 r"(?:[\w.']+\.)?" + short + r"(?=\s|[:(])", re.M)
        for module, href in row["module_sources"]:
            path = root / href
            if path.is_file() and declaration.search(path.read_text(encoding="utf-8")):
                sources.append(f'<a href="{escape(href, quote=True)}"><code>{escape(name)}</code></a>')
                break
    return (f'<li id="{ident}" data-entry-key="{key}" data-foundation="{key}" data-foundation-status="{status}">'
            f'<span id="result-{key}" class="previous-anchor" aria-hidden="true"></span>'
            f'<details id="details-{ident}" class="result-notes"><summary><span class="result-name">'
            f'{escape(row["title"])}</span> <span class="paper-badge paper-status-{status}">'
            f'{LABELS[status]}</span></summary>{paragraphs}<p>{" · ".join(sources)}</p></details>'
            f'{paper_uses(uses, by_key)}</li>')


def chapter(key, title, entries):
    return (f'<details class="paper-section" id="paper-section-{escape(key)}">'
            f'<summary>{escape(title)}</summary><ul class="paper-entries">'
            +"\n".join(entries)+"</ul></details>")


def project_milestones(by_key):
    groups = [
        ("M0", "Algebraic definitions, the main proposition, and basic lemmas on signs, multiplicities, and ranges.",
         ["main_statement", "classical_pair_def", "hc_module_def", "real_parameter_def",
          "rational_level_def", "first_level_core", "image_core"]),
        ("M1", "Cohomological induction, the lowest-type correspondence and bottom-layer signature transfer.",
         [*PRINCIPAL, "2.3"]),
        ("M2", "Spectral separation, selection of tempered summands and deformation of the invariant form.",
         [key for key in by_key if key.startswith("3.")]),
        ("M3", "The real classical families of Sections 4–9.",
         [f"{i}.case" for i in range(4, 10)]),
        ("M4", "The main theorem, central coverings and products.", ["1.1", "10.1", "10.2"]),
    ]
    items = []
    complete = {"verified", "formalized", "hypothesis-stated"}
    conditional = {"conditional-proof", "external-statement"}
    for code, text, keys in groups:
        states = {state(by_key[k]) for k in keys}
        if states <= complete:
            level, mark, desc = "complete", "✓", "Complete"
        elif "conditional-proof" in states and states <= complete | conditional:
            level, mark, desc = "conditional", "◐", "Conditional results remain"
        else:
            level, mark, desc = "open", "□", "Open"
        items.append(f'<li data-milestone="{code}" data-milestone-status="{level}" '
                     f'data-complete="{str(level == "complete").lower()}"><span aria-hidden="true">{mark}</span>'
                     f'<span><strong>{desc}</strong>. {escape(text)}</span></li>')
    return ('<details id="milestones"><summary>Project milestones</summary><ul class="milestones">'
            +"".join(items)+"</ul></details>")


def admissions_note(admissions, by_key):
    if not admissions:
        content = "<p>The project records no Lean admissions.</p>"
    else:
        internal = {"wong-unitary-directional-signatures": "3.1", "wong-unitary-boundary-signatures": "3.2"}
        items = []
        for a in admissions:
            if a["id"] in internal:
                continue
            ref = escape(a["source"])
            if a.get("source_url"):
                ref = f'<a href="{escape(a["source_url"], quote=True)}">{ref}</a>'
            items.append(f'<li><strong>{escape(a["title"])}</strong> {escape(a["statement"])} '
                         f'<small class="admission-uses">{ref}</small></li>')
        results = " and ".join(entry_link(by_key[k]) for k in internal.values())
        content = ('<p>The <a href="docs/knowledge/paper/admissions.md">register</a> records the '
                   'hypotheses used in the proofs. The unitary signature results supplied to Section 4 '
                   f'are {results}. Their entries give the hypotheses of their proofs.</p>'
                   '<p><strong>External results assumed</strong></p><ol>' + "".join(items) + "</ol>")
    return f'<details id="admitted-results"><summary>Representation-theoretic inputs</summary>{content}</details>'


def render_page(root, katex_path, updated):
    catalogue, sections, signature = read_catalogue(root)
    auxiliary = induction_auxiliaries(catalogue)
    rows = page_rows(catalogue, auxiliary)
    uses = direct_paper_uses(rows)
    by_key = {row["key"]:row for row in rows}
    checked = {row["key"] for row in rows if row["checked"]}
    cache = mathml_cache(rows, katex_path)
    contents = {}
    for row in rows:
        if "." in row["key"]:
            group = section(row["key"])
            contents.setdefault(group, []).append(result_entry(row, by_key, cache, signature))
    library = [key for key in uses if key not in PRINCIPAL]
    foundations = chapter("foundations", sections["foundations"],
                          [supporting_entry(by_key[k], uses[k], by_key, cache, root) for k in library])
    induction = chapter("cohomological-induction", "Principal theorems of cohomological induction",
                        [result_entry(by_key[key], by_key, cache, signature, uses.get(key)) for key in PRINCIPAL])
    chapters = "\n".join(chapter(k, sections[k], group) for k, group in contents.items())
    admissions = json.loads((root/"docs/knowledge/paper/admissions.json").read_text(encoding="utf-8"))
    numbered = sum("." in key for key in by_key)
    if "1.1" in checked:
        main_status = "Theorem 1.1 has a checked Lean proof."
    elif by_key["1.1"].get("statement_checked"):
        main_status = "The proposition for Theorem 1.1 is checked. Its proof remains open."
    else:
        main_status = "Theorem 1.1 remains a proposed Lean declaration."
    graph = render_dependency_graph(rows, anchor)
    manuscript = by_key["1.1"]["source_spans"][0][2].split("#")[0]
    manuscript_title = escape(by_key["1.1"]["manuscript_title"])
    style = (SCRIPTS/"progress.css").read_text(encoding="utf-8")
    navigation = (SCRIPTS/"progress_navigation.js").read_text(encoding="utf-8")
    library_aliases = sorted(r["key"] for r in catalogue if r["key"] not in by_key and r["key"] not in auxiliary)
    navigation = navigation.replace("LIBRARY_ALIASES", json.dumps(library_aliases))
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="The classical first-level signature theorem, proof status and mathematical prerequisites.">
<meta name="dcterms.modified" content="{escape(updated, quote=True)}">
<title>{manuscript_title}</title><style>{style}
{GRAPH_CSS}</style></head><body><main>
<header><h1>{manuscript_title}</h1>
<p class="goal"><a href="#{anchor('1.1')}">Theorem 1.1 and its formalization</a> · {source_link(manuscript+'#page=33', 'Proof in the paper (p. 33)')}</p>
<p class="source-status">{main_status}</p>
<div class="updated"><a href="docs/outline/FPP-algebraic-blueprint.pdf">Printable blueprint</a> · <a href="#dependency-graph">Dependency graph</a> · <a href="#paper-section-foundations">Supporting library</a> · <a href="#{anchor('compact')}">Exact compact multiplicities</a></div></header>
{project_milestones({r["key"]: r for r in catalogue})}
{admissions_note(admissions, by_key)}
<p>The <a href="#paper-section-cohomological-induction">principal theorems of cohomological induction</a> include <a href="#{anchor('algebraic_injective_resolutions')}">existence</a>, <a href="#{anchor('zuckerman_resolution_independence')}">independence of the realization</a> and the <a href="#{anchor('bernstein_zuckerman_compact_multiplicity')}">middle-degree comparison</a>. Its application to first-level signatures uses <a href="#{anchor('2.3')}">Theorem 2.3</a>.</p>
<section id="paper-results"><h2>Results of the paper</h2>
<p class="paper-status-help">“Verified in Lean” means that Lean checked the proof under the stated hypotheses, allowing cited results from the literature. “Conditional result checked in Lean” means that the proof still requires an unproved result or construction specific to this paper. “Statement formalized” records only the statement of an external result.</p>
{chapters}</section>
{induction}
{foundations}
<details id="verification" class="verification"><summary>Dependency and verification notes</summary>
<p>The {numbered} paper entries include the six family conclusions. The library lists {len(library)} direct supporting results. The four principal cohomological-induction results appear separately.</p>
<p><a href="docs/knowledge/development.md">Order of formalization</a> · <a href="docs/knowledge/paper/status.json">Verification record</a> · {source_link(manuscript, 'Paper')}</p></details>
{graph}
</main><script>{navigation}</script></body></html>
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--updated", help="ISO timestamp for report metadata")
    parser.add_argument("--katex", type=Path, help="path to a local KaTeX CommonJS module")
    args = parser.parse_args()
    updated = args.updated or datetime.now(timezone(timedelta(hours=8))).isoformat(timespec="minutes")
    (ROOT/"progress.html").write_text(render_page(ROOT, args.katex, updated), encoding="utf-8", newline="\n")
