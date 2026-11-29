"""Build the FPP offline report from the paper chapters and their supporting entries."""

import argparse
from datetime import datetime, timedelta, timezone
from html import escape
import json
from pathlib import Path
from urllib.parse import quote

from progress_content import mathml_cache, read_catalogue, rich
from progress_graph import GRAPH_CSS, render_dependency_graph


ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
LABELS = {
    "proved": "Proved in Lean",
    "not-formalized": "Not formalized",
    "paper-input": "External result (unproved in Lean)",
}


def anchor(key):
    prefix = "paper-result-" if "." in key else "foundation-"
    return prefix + key.lower().replace(".", "-").replace("_", "-")


def state(row):
    if row["checked"]:
        return "proved"
    if row["coverage"] == "paper-input":
        return "paper-input"
    return "not-formalized"


def section(key):
    return key.split(".", 1)[0] if "." in key else "foundations"


def label(row):
    if "." in row["key"]:
        return f'{row["kind"]} {row["key"]}'
    return row["title"]


def source_link(path, text):
    url = quote(str(path).replace("\\", "/"), safe="/._-#=")
    return f'<a href="{escape(url, quote=True)}">{escape(text)}</a>'


def entry_link(row):
    status = state(row)
    return (f'<a class="dependency dependency-{status}" href="#{anchor(row["key"])}" '
            f'title="{escape(LABELS[status])}">{escape(label(row))}</a>')


def result_entry(row, by_key, cache, signature):
    key = row["key"]
    numbered = "." in key
    status = state(row)
    ident = anchor(key)
    note = f'scope-{ident}'
    paper_uses = [by_key[k] for k in row["uses"] if "." in k]
    supporting = [by_key[k] for k in row["uses"] if "." not in k]
    visible = paper_uses if numbered else [by_key[k] for k in row["uses"]]
    heading = "Paper prerequisites" if numbered else "Prerequisites"
    if visible:
        dependencies = " · ".join(entry_link(r) for r in visible)
    elif supporting and numbered:
        dependencies = f'<a href="#{note}">Supporting theory; see formal sources.</a>'
    else:
        dependencies = "None recorded."
    meta = (f'data-paper-result="{escape(key)}" data-paper-status="{status}"' if numbered else
            f'data-foundation="{escape(key)}" data-foundation-status="{status}"')
    title = f'<div class="result-title">{rich(row["title"], cache)}</div>' if numbered else ""
    notes = [
        f'<p class="math-text"><strong>Statement.</strong> {rich(row["statement"], cache)}</p>',
        '<p><strong>Proof plan.</strong></p><ol class="proof-steps">' +
        "".join(f'<li class="math-text">{rich(step, cache)}</li>' for step in row["plan"]) + "</ol>",
        f'<p><strong>{"Scope." if row["checked"] else "Verification required."}</strong> {rich(row["check"], cache)}</p>',
    ]
    if numbered and supporting:
        notes.append("<p><strong>Algebraic prerequisites</strong> " +
                     " · ".join(entry_link(r) for r in supporting) + "</p>")
    if row["checked"]:
        notes.append("<p><strong>Verified Lean declarations</strong></p><ul class=\"source-list\">" +
                     "".join(f"<li><code>{escape(decl)}</code></li>" for decl in row["declarations"]) + "</ul>")
    elif key == "1.1":
        notes.append(f"<p><strong>Proposed Lean statement</strong></p><pre><code>{escape(signature)}</code></pre>")
    elif row["target"]:
        notes.append(f'<p><strong>Proposed Lean declaration</strong> <code>ClassicalFPP.{escape(row["target"])}</code></p>')
    sources = [source_link(row["node_source"], "Blueprint entry")]
    if numbered:
        sources.insert(0, source_link(row["source"], "Paper chapter"))
    for module in row["modules"]:
        sources.append(source_link("lean/"+module.replace(".", "/")+".lean", module+".lean"))
    if row["pages"]:
        first = row["pages"].split("–")[0].split(",")[0].strip()
        pdf = "paper/FPP_Classical_Corrected_Proofs.pdf"+(f"#page={first}" if first.isdigit() else "")
        sources.append(source_link(pdf, f'Manuscript pp. {row["pages"]}'))
    notes.append('<ul class="source-list">'+"".join(f"<li>{link}</li>" for link in sources)+"</ul>")
    return (f'<li id="{ident}" {meta} data-entry-key="{escape(key)}">'
            f'<span id="result-{escape(key)}" class="previous-anchor" aria-hidden="true"></span>'
            f'<div class="result-heading"><a class="result-name" href="#{note}">{escape(label(row))}</a>'
            f'<span class="paper-badge paper-status-{status}">{LABELS[status]}</span></div>{title}'
            f'<p class="dependencies"><strong>{heading}</strong> {dependencies}</p>'
            f'<details id="{note}" class="result-notes"><summary>Scope and formal sources</summary>'
            +"\n".join(notes)+"</details></li>")


def chapter(key, title, entries):
    return (f'<details class="paper-section" id="paper-section-{escape(key)}">'
            f'<summary>{escape(title)}</summary><ul class="paper-entries">'
            +"\n".join(entries)+"</ul></details>")


def project_milestones(by_key):
    # Each milestone closes only when all the corresponding entries have proofs.
    groups = [
        ("M0", "First-level sign witnesses, compact image multiplicities, and the weakly good inequalities.",
         ["first_level_core", "image_core", "weak_range_core"]),
        ("M1", "The long-intertwiner image and the selected irreducible quotient.", ["image", "2.6", "2.7"]),
        ("M2", "Residual deformation and first-level signatures.", ["2.8"]),
        ("M3", "Signatures for all classical families.", ["4.3", "5.2", "6.7", "7.4", "8.5", "9.7", "10.2"]),
        ("M4", "The main theorem, central quotients, and the rank-one and spherical refinements.",
         ["1.1", "11.1", "11.2", "7.5", "A.1", "A.2"]),
    ]
    items = []
    for code, text, keys in groups:
        done = all(by_key[k]["checked"] for k in keys)
        mark, desc = ("✓", "Complete") if done else ("□", "Incomplete")
        items.append(f'<li data-milestone="{code}" data-complete="{str(done).lower()}"><span '
                     f'aria-label="{desc}">{mark}</span><span><strong>{code}</strong> {escape(text)}</span></li>')
    return ('<details id="milestones"><summary>Project milestones</summary><ul class="milestones">'
            +"".join(items)+"</ul></details>")


def admissions_note(admissions):
    if not admissions:
        content = "<p>The project records no Lean admissions.</p>"
    else:
        content = "<ol>"+"".join(f'<li><strong>{escape(a["title"])}</strong> '
                                 f'{escape(a["statement"])}</li>' for a in admissions)+"</ol>"
    return f'<details id="admitted-results"><summary>Admitted results</summary>{content}</details>'


def render_page(root, katex_path, updated):
    rows, sections, signature = read_catalogue(root)
    by_key = {row["key"]:row for row in rows}
    checked = {row["key"] for row in rows if row["checked"]}
    cache = mathml_cache(rows, katex_path)
    contents = {}
    for row in rows:
        group = section(row["key"])
        contents.setdefault(group, []).append(result_entry(row, by_key, cache, signature))
    foundations = chapter("foundations", sections["foundations"], contents.pop("foundations"))
    chapters = "\n".join(chapter(k, sections[k], group) for k, group in contents.items())
    admissions = json.loads((root/"docs/knowledge/paper/admissions.json").read_text(encoding="utf-8"))
    numbered = sum("." in key for key in by_key)
    checked_support = sum("." not in key for key in checked)
    main_status = ("Theorem 1.1 has a checked Lean proof." if "1.1" in checked else
                   "Theorem 1.1 remains a proposed Lean declaration.")
    graph = render_dependency_graph(rows, anchor, checked)
    style = (SCRIPTS/"progress.css").read_text(encoding="utf-8")
    navigation = (SCRIPTS/"progress_navigation.js").read_text(encoding="utf-8")
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="The classical first-level signature theorem, proof status and mathematical prerequisites.">
<title>FPP Level p progress</title><style>{style}
{GRAPH_CSS}</style></head><body><main>
<header><h1>FPP Level p progress</h1>
<p class="goal">Formalize first-level signatures outside the fundamental parallelepiped for classical Harish–Chandra modules.</p>
<div class="updated">Updated <time datetime="{escape(updated)}">{escape(updated)}</time> · Available offline · <a href="#dependency-graph">Dependency graph</a></div></header>
{project_milestones(by_key)}
{admissions_note(admissions)}
<section id="paper-results"><h2>Numbered paper results</h2>
{chapters}</section>
{foundations}
<details id="verification" class="verification"><summary>Dependency and verification notes</summary>
<p>The catalogue contains {numbered} numbered entries and {len(rows)-numbered} supporting entries. {checked_support} supporting entries have Lean proofs. {main_status}</p>
<p>“Paper prerequisites” lists the numbered results used in the proof plan. “Scope and formal sources” gives the statement, proof plan, algebraic prerequisites and Lean sources. An external result carries its own proof obligation in Lean.</p>
<p><a href="docs/knowledge/paper/B.md">Appendix B. Proof dependencies and singular parameters</a> · <a href="docs/knowledge/paper/status.json">Verification record</a> · <a href="paper/FPP_Classical_Corrected_Proofs.pdf">Manuscript</a></p></details>
{graph}
</main><script>{navigation}</script></body></html>
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--updated", help="ISO timestamp for the edition of this report")
    parser.add_argument("--katex", type=Path, help="path to a local KaTeX CommonJS module")
    args = parser.parse_args()
    updated = args.updated or datetime.now(timezone(timedelta(hours=8))).isoformat(timespec="minutes")
    (ROOT/"progress.html").write_text(render_page(ROOT, args.katex, updated), encoding="utf-8", newline="\n")
