"""Read the FPP paper catalogue and typeset its mathematics for the offline report."""

from graphlib import TopologicalSorter
from html import escape
import json
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import urlsplit

import yaml


RESULT = re.compile(r"^## ([\w -]+?) (\d+\.(?:\d+[a-z]?|case)) — (.+)$", re.M)
CONTENT = re.compile(
    r"^\*\*Statement\.\*\*\s*(?P<statement>.*?)"
    r"^\*\*(?:Construction|Proof plan)\.\*\*\s*(?P<plan>.*?)"
    r"^\*\*(?:Verification required|Scope)\.\*\*[ \t]*(?P<check>.*?)(?:\n\s*\n|\Z)",
    re.M | re.S,
)
CONTENT_WITHOUT_CHECK = re.compile(
    r"^\*\*Statement\.\*\*\s*(?P<statement>.*?)"
    r"^\*\*(?:Construction|Proof plan)\.\*\*\s*(?P<plan>.*?)(?:\n\s*\n|\Z)",
    re.M | re.S,
)
PROVED_CONTENT = re.compile(CONTENT.pattern.replace("Construction|Proof plan", "Construction|Proof plan|Proof"),
                            re.M | re.S)
PROVED_CONTENT_WITHOUT_CHECK = re.compile(
    CONTENT_WITHOUT_CHECK.pattern.replace("Construction|Proof plan", "Construction|Proof plan|Proof"),
    re.M | re.S)
FORMAL_RESULT = re.compile(
    r"^\*\*(?:Statement|Theorem|Proposition|Lemma|Corollary)(?: \d+(?:\.\d+)*)?"
    r"(?: \([^\n]*?\))?\.\*\*", re.M
)
FORMAL_PROOF = re.compile(r"^\*\*Proof\.\*\*", re.M)
HYPOTHESIS = re.compile(r"^\*\*Hypothesis\.\*\*\s*(.*?)^\*\*Lean statement\.\*\*\s*"
                        r"~~~lean\n(.*?)^~~~", re.M | re.S)
TARGET = re.compile(r"^(?:Proposed declaration|Proposed intermediate identity|Named external input)"
                    r"\s*·\s*\x60ClassicalFPP\.(\w+(?:\.\w+)*)\x60", re.M)
EXISTING = re.compile(r"^\*\*Existing declarations\.\*\*\s*(.*?)(?:\n\s*\n|\Z)", re.M | re.S)
LINK = re.compile(r"\[([^\]\n]+)\]\(([^)\s]+)\)")
NODE_REF = re.compile(r"\[\[node:([\w.]+)\|([^\]]+)\]\]")

STATUS_LABELS = {
    "verified": "Verified in Lean",
    "conditional-proof": "Conditional result checked in Lean",
    "formalized": "Definition checked in Lean",
    "hypothesis-stated": "Hypothesis stated in Lean",
    "statement-checked": "Statement checked · proof outstanding",
    "external-statement": "Statement formalized",
    "external-statement-review": "Statement needs review",
    "not-formalized": "Not formalized",
    "paper-input": "External result (unproved in Lean)",
}


LOCATOR = re.compile(
    r"\b(?:theorems?|thms?\.?|propositions?|props?\.?|lemmas?|corollary|corollaries|"
    r"equations?|formulas?)\s+\(?\d", re.I)


def cited_external(condition):
    """Look for a named source and a numbered result, including print citations."""
    if condition["kind"] != "external":
        return False
    refs = LINK.sub(lambda m: m[1] if urlsplit(m[2]).netloc else "", condition.get("references", ""))
    for ref in refs.split("·"):
        if match := LOCATOR.search(ref):
            source = ref[:match.start()].strip(" ,.")
            if source and source.casefold() != "manuscript":
                return True
    return False


def result_status(row):
    if row.get("lean_hypothesis"):
        return "hypothesis-stated"
    if row["checked"] and row.get("unproved_dependencies"):
        return "conditional-proof"
    if row["coverage"] == "conditional-proof" and row["checked"]:
        conditions = row.get("conditions", [])
        if (row.get("statement_alignment") in {None, "aligned"} and conditions
                and all(c["kind"] in {"hypothesis", "dependency"} or cited_external(c) for c in conditions)):
            return "verified"
        return "conditional-proof"
    if row["checked"]:
        return "formalized" if row["kind"] == "Definition" else "verified"
    if row["coverage"] == "paper-input":
        if row.get("statement_checked"):
            return ("external-statement" if row.get("statement_alignment") == "aligned"
                    else "external-statement-review")
        return "paper-input"
    return "statement-checked" if row.get("statement_checked") else "not-formalized"


def classify_dependencies(rows):
    """Propagate open internal prerequisites through the numbered results."""
    paper = {r["key"]: r for r in rows if "." in r["key"]}
    deps = {k: [d for d in r["uses"] if d in paper] for k, r in paper.items()}
    for key in TopologicalSorter(deps).static_order():
        row = paper[key]
        for c in row["conditions"]:
            if c["kind"] == "dependency" and c["key"] not in deps[key]:
                raise ValueError(f"Unregistered dependency of {key}: {c['key']}")
        row["unproved_dependencies"] = [
            d for d in deps[key] if paper[d]["coverage"] != "paper-input"
            and result_status(paper[d]) not in {"verified", "formalized", "hypothesis-stated"}
        ]


# The checked nodes contain several declarations. These are their displayed results.
PRIMARY = {
    "2.3": "ClassicalFPP.theorem23_left_multiplicities",
    "first_level_core": "ClassicalFPP.indefinite_firstLevel_of_witnesses",
    "image_core": "ClassicalFPP.imageMultiplicityEquivOfSemisimple",
    "weak_range_core": "ClassicalFPP.inWeaklyGoodRange_of_goodRange",
}


def node_key(node_id):
    prefix, sep, name = node_id.partition(".")
    if prefix != "classical_fpp" or not sep:
        raise ValueError(f"Unknown blueprint node identifier {node_id!r}")
    numbered = re.fullmatch(r"result_(\d+)_(\d+[a-z]?|case)", name)
    if numbered:
        return numbered[1] + "." + numbered[2]
    return name


def report_links(text, source, root):
    """Turn a reference to another result into a link within this same file."""
    def link(match):
        label, href = match.groups()
        uri = urlsplit(href)
        if uri.scheme or not uri.path:
            return match[0]
        target = (source.parent / uri.path).resolve()
        section_ref = re.fullmatch(r"result-(\d+)-(\d+[a-z]?|case)", uri.fragment)
        if section_ref and target.parent.name == "paper":
            return f"[{label}](#result-{section_ref[1]}.{section_ref[2]})"
        if target.parent.name == "ClassicalFPP.Foundations" and target.suffix == ".md":
            return f"[{label}](#result-{target.stem})"
        href = target.relative_to(root).as_posix()
        if uri.fragment:
            href += "#" + uri.fragment
        return f"[{label}]({href})"

    def node_reference(match):
        key = node_key(match[1])
        return f"[{match[2]}](#result-{key})"

    return NODE_REF.sub(node_reference, LINK.sub(link, text))


def read_catalogue(root):
    """Return the result rows, chapter titles, and intended main Lean statement."""
    root = Path(root).resolve()
    knowledge = root / "docs" / "knowledge"
    config = yaml.safe_load((knowledge / "mdblueprint.yml").read_text(encoding="utf-8"))
    lean_config = config["lean"]
    artifacts = {s["id"]: s for s in config["sources"]["library"]}
    repositories = {r["id"]: r for r in lean_config["repositories"]}

    def module_sources(lean):
        repository = lean.get("repository", lean_config["default_repository"])
        result = []
        for module in lean.get("modules", []):
            path = module.replace(".", "/") + ".lean"
            if repository == lean_config["default_repository"]:
                href = "lean/" + path
            else:
                repo = repositories[repository]
                href = repo["source_url_template"].format(
                    web_url=repo["web_url"], revision=repo["revision"], path=path, line=1)
            result.append((module, href))
        return result

    paper = knowledge / "paper"
    registry = json.loads((paper / "status.json").read_text(encoding="utf-8"))
    report = Path("checkpoints/section-four-verification-20261221/verification.json")
    verified = json.loads((root / report).read_text(encoding="utf-8"))["registered_results"] if (root / report).is_file() else {}
    nodes = {}
    for directory in ["nodes", "staged"]:
        for path in sorted((knowledge / directory).rglob("*.md")):
            source = path.read_text(encoding="utf-8")
            if not source.startswith("---\n"):
                continue
            _, metadata, body = source.split("---\n", 2)
            meta = yaml.safe_load(metadata)
            key = node_key(meta["id"])
            if key in nodes:
                raise ValueError(f"Duplicate blueprint node {key} in {path}")
            nodes[key] = (meta, body, path)

    chapters = {}
    entries = {}
    signature = None
    for path in sorted(paper.glob("*.md")):
        if not re.fullmatch(r"\d+", path.stem):
            continue
        section = path.stem.lstrip("0")
        text = path.read_text(encoding="utf-8")
        chapters[section] = text.splitlines()[0].removeprefix("# ")
        headings = list(RESULT.finditer(text))
        for i, heading in enumerate(headings):
            kind, key, title = heading.groups()
            if key in entries or key.split(".")[0] != section:
                raise ValueError(f"Misplaced or duplicate result {key} in {path}")
            end = headings[i + 1].start() if i + 1 < len(headings) else len(text)
            contents = text[heading.end():end]
            entries[key] = (kind, title, contents, path)
            if key == "1.1":
                match = re.search(r"^(~~~|```)lean\s*\n(.*?)^\1\s*$", contents, re.M | re.S)
                if not match:
                    raise ValueError("The intended Lean statement is missing from Theorem 1.1.")
                signature = match[2].strip()
    if entries.keys() != registry.keys() or not signature:
        raise ValueError("The numbered paper results and their status registry disagree.")

    chapters["foundations"] = "Supporting results used in the proof"
    foundations = sorted(key for key, (_, _, path) in nodes.items()
                         if path.parent.name == "ClassicalFPP.Foundations")
    order = [*entries, *foundations]
    if len(order) != len(nodes) or set(order) != nodes.keys():
        raise ValueError("The chapters and supporting results do not cover every blueprint node.")

    rows = []
    for key in order:
        meta, body, node_path = nodes[key]
        numbered = key in entries
        kind, title, contents, source = entries.get(
            key, (meta["kind"].capitalize(), meta["title"], body, node_path)
        )
        # A checked conditional implication can still await alignment with the paper.
        checked = meta["status"] in {"formalized", "proved"} or (
            numbered and registry[key]["coverage"] == "conditional-proof"
            and meta.get("verification", {}).get("proof") == "accepted")
        if checked and kind == "External theorem":
            kind = "Theorem"
        formal_exposition = False
        lean_hypothesis = None
        parser = PROVED_CONTENT if numbered and checked else CONTENT
        parts = parser.search(contents)
        if not parts:
            fallback = PROVED_CONTENT_WITHOUT_CHECK if numbered and checked else CONTENT_WITHOUT_CHECK
            parts = fallback.search(contents)
        if parts:
            statement = parts["statement"]
            check = parts.groupdict().get("check") or ""
            steps = re.split(r"^\d+\.\s+", parts["plan"].strip(), flags=re.M)
            if len(steps) < 2 or steps[0].strip():
                raise ValueError(f"Expected numbered proof steps in {source} ({key}).")
            plan = steps[1:]
        elif numbered and kind == "Hypothesis" and checked and (hypothesis := HYPOTHESIS.search(contents)):
            statement, lean_hypothesis = hypothesis[1].strip(), hypothesis[2].strip()
            plan, check = [], ""
        elif checked and not numbered and (first := FORMAL_RESULT.search(contents)):
            formal_exposition = True
            exposition = re.sub(r"\A# [^\n]+\n+", "", contents.strip())
            scope = re.search(r"^\*\*Scope\.\*\*\s*", exposition, re.M)
            statement = exposition[:scope.start()].strip() if scope else exposition
            check = exposition[scope.end():].strip() if scope else ""
            if len(FORMAL_RESULT.findall(statement)) != len(FORMAL_PROOF.findall(statement)):
                raise ValueError(f"Expected a proof for every formal result in {source} ({key}).")
            plan = []
        else:
            raise ValueError(f"Expected a statement, proof plan and verification note in {source} ({key}).")
        lean = meta.get("lean", {})
        declarations = lean.get("declarations", [])
        recorded = checked and key in verified and declarations == [d["name"] for d in verified[key]]
        if checked:
            target = PRIMARY.get(key, declarations[-1])
            if target not in declarations:
                raise ValueError(f"Primary result {target} is missing from the declarations for {key}.")
            target = target.removeprefix("ClassicalFPP.")
        else:
            target_match = TARGET.search(contents)
            if not target_match and not numbered:
                raise ValueError(f"Could not find the proposed Lean name for {key}.")
            target = target_match[1] if target_match else None
        existing = []
        if numbered and (cited := EXISTING.search(contents)):
            existing = re.findall(r"`([^`\n]+)`", cited[1])
            if not existing:
                raise ValueError(f"No Lean declaration is named in the existing-declarations paragraph of {key}.")
        uses = [node_key(s) for s in meta["uses"]]
        if numbered:
            status = registry[key]
            paper_uses = set(status["depends_on"]) | {node_key(s) for s in status["foundation_nodes"]}
            if key not in map(node_key, status["nodes"]) or set(uses) != paper_uses:
                raise ValueError(f"Paper status and blueprint node dependencies disagree for {key}.")
        spans = []
        for span in meta.get("source", {}).get("spans", []):
            artifact = artifacts[span["artifact"]]
            locator = span["locator"]
            if kind == "Theorem":
                locator = locator.replace("External theorem ", "Theorem ")
            first_page = re.match(r"pp?\.\s*(\d+)", locator)
            href = artifact.get("url")
            if artifact.get("path"):
                href = (knowledge / artifact["path"]).resolve().relative_to(root).as_posix()
                if first_page and href.lower().endswith(".pdf"):
                    href += "#page=" + first_page[1]
            spans.append((artifact.get("short") or artifact["title"], locator, href))
        rows.append({
            "key": key, "kind": kind, "title": title, "target": target,
            "section_title": chapters[key.partition(".")[0]] if numbered else None,
            "statement": report_links(statement.strip(), source, root),
            "plan": [report_links(s.strip(), source, root) for s in plan],
            "check": report_links(check.strip(), source, root), "uses": uses,
            "formal_exposition": formal_exposition, "lean_hypothesis": lean_hypothesis,
            "source_spans": spans,
            "verification_report": ("lean/verification/README.md" if checked and key == "2.3"
                                    else report.with_suffix(".md").as_posix() if recorded else None),
            "checked": checked, "declarations": declarations, "modules": lean.get("modules", []),
            "existing_declarations": existing,
            "module_sources": module_sources(lean),
            "coverage": registry[key]["coverage"] if numbered else meta["status"],
            "conditions": registry[key].get("conditions", []) if numbered else [],
            "statement_alignment": registry[key].get("statement_alignment") if numbered else None,
            "source": source.relative_to(root).as_posix()
                      + ("#result-" + key.lower().replace(".", "-") if numbered else ""),
            "node_source": node_path.relative_to(root).as_posix(),
        })
    main_row = next(row for row in rows if row["key"] == "1.1")
    main_row["manuscript_title"] = artifacts["classical-fpp-revised"]["title"]
    statement_definitions = {
        "1.1": "main_statement", "2.3": "external_bottom_layer_statement",
        "2.4": "external_hermitian_statement",
        "3.1": "external_unitary_statements", "3.2": "external_unitary_statements",
    }
    for row in rows:
        key = statement_definitions.get(row["key"])
        definition = nodes.get(key) if key else None
        row["statement_checked"] = bool(
            definition and key in row["uses"] and definition[0]["status"] == "formalized")
        if row["statement_checked"]:
            # Retain the proof alongside a separately formalized statement.
            statement = definition[0]["lean"]
            row["modules"] = list(dict.fromkeys(row["modules"] + statement["modules"]))
            row["module_sources"] = list(dict.fromkeys(row["module_sources"] + module_sources(statement)))
    for row in rows:
        if missing := set(row["uses"]).difference(nodes):
            raise ValueError(f"Unknown prerequisites for {row['key']}: {sorted(missing)}")
    classify_dependencies(rows)
    return rows, chapters, signature


MATH = re.compile(
    r"(?<!\\)\$\$(?P<display>.*?)(?<!\\)\$\$|(?<!\\)\$(?P<inline>(?:\\.|[^$])*?)(?<!\\)\$"
    r"|\\\((?P<paren>.*?)\\\)|\\\[(?P<bracket>.*?)\\\]", re.S
)


def math_key(match):
    form = match.lastgroup
    return match[form], form in {"display", "bracket"}


def native_variants(markup):
    """Use Unicode mathematical alphabets for variants unsupported in MathML Core."""
    def replace(match):
        tag, variant, value = match.groups()
        result = []
        for ch in value:
            if ch.isdigit():
                suffix = unicodedata.name(ch)
            else:
                suffix = ("CAPITAL " if ch.isupper() else "SMALL ") + ch.upper()
            names = ["MATHEMATICAL " + variant.upper() + " " + suffix]
            if variant == "fraktur":
                names.append("BLACK-LETTER " + suffix)
            if variant == "double-struck":
                names.append("DOUBLE-STRUCK " + suffix)
            for name in names:
                try:
                    result.append(unicodedata.lookup(name))
                    break
                except KeyError:
                    pass
            else:
                return match[0]
        return f'<{tag} mathvariant="normal">{"".join(result)}</{tag}>'

    return re.sub(r'<(mi|mn) mathvariant="(fraktur|double-struck|bold)">([A-Za-z0-9]+)</\1>',
                  replace, markup)


def mathml_cache(rows, katex_path=None):
    """Typeset each distinct formula once with a local installation of Node KaTeX."""
    formulas = {}
    for row in rows:
        for passage in (row["title"], row["statement"], *row["plan"], row["check"],
                        *(c[field] for c in row.get("conditions", []) for field in ("statement", "references"))):
            for match in MATH.finditer(passage):
                formulas.setdefault(math_key(match), row["key"])
    if not formulas:
        return {}
    driver = r"""
const fs = require("node:fs");
const katex = require(process.argv[1]);
const items = JSON.parse(fs.readFileSync(0, "utf8"));
const results = items.map(([tex, display, key]) => {
  try {
    return katex.renderToString(tex, {output: "mathml", displayMode: display,
      throwOnError: true, strict: false, trust: false, maxExpand: 2000});
  } catch (error) {
    throw new Error(key + " / " + tex + "\n" + error.message);
  }
});
process.stdout.write(JSON.stringify(results));
"""
    module = str(Path(katex_path).resolve()) if katex_path is not None else "katex"
    items = [[tex, display, key] for (tex, display), key in formulas.items()]
    proc = subprocess.run(["node", "-e", driver, module], cwd=Path(__file__).resolve().parents[1],
                          input=json.dumps(items), capture_output=True, text=True, encoding="utf-8")
    if proc.returncode:
        raise ValueError("Could not typeset the catalogue with Node KaTeX.\n" + proc.stderr)
    return dict(zip(formulas, map(native_variants, json.loads(proc.stdout)), strict=True))


PROSE = re.compile(LINK.pattern + r"|\*\*([^*]+)\*\*|__([^_]+)__|\x60([^\x60]+)\x60")


def rich(text, cache):
    """Render links and emphasis, including those enclosing a mathematical expression."""
    parts = []
    pos = 0
    while pos < len(text):
        math = MATH.search(text, pos)
        markup = PROSE.search(text, pos)
        matches = [m for m in (math, markup) if m]
        if not matches:
            break
        match = min(matches, key=lambda m: m.start())
        parts.append(escape(text[pos:match.start()]))
        if match is math:
            key = math_key(match)
            cls = "display" if key[1] else "inline"
            parts.append(f'<span class="formula {cls}">{cache[key]}</span>')
        else:
            label, href, bold, bold_alt, code = match.groups()
            if href is not None:
                label_html = rich(label, cache)
                safe = urlsplit(href).scheme in {"", "http", "https"}
                parts.append(f'<a href="{escape(href, quote=True)}">{label_html}</a>'
                             if safe else label_html)
            elif code is not None:
                parts.append("<code>" + escape(code) + "</code>")
            else:
                parts.append("<strong>" + rich(bold or bold_alt, cache) + "</strong>")
        pos = match.end()
    return "".join([*parts, escape(text[pos:])])
