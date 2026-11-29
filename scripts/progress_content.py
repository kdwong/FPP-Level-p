"""Read the FPP paper catalogue and typeset its mathematics for the offline report."""

from html import escape
import json
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import urlsplit

import yaml


RESULT = re.compile(r"^## ([\w -]+?) ((?:\d+|[A-Z])\.\d+[a-z]?) — (.+)$", re.M)
CONTENT = re.compile(
    r"^\*\*Statement\.\*\*\s*(?P<statement>.*?)"
    r"^\*\*Proof plan\.\*\*\s*(?P<plan>.*?)"
    r"^\*\*(?:Verification required|Scope)\.\*\*[ \t]*(?P<check>.*?)(?:\n\s*\n|\Z)",
    re.M | re.S,
)
TARGET = re.compile(r"^(?:Proposed declaration|Proposed intermediate identity|Named external input)"
                    r"\s*·\s*\x60ClassicalFPP\.(\w+)\x60", re.M)
LINK = re.compile(r"\[([^\]\n]+)\]\(([^)\s]+)\)")
NODE_REF = re.compile(r"\[\[node:([\w.]+)\|([^\]]+)\]\]")

# The checked nodes contain several declarations. These are their displayed results.
PRIMARY = {
    "first_level_core": "ClassicalFPP.indefinite_firstLevel_of_witnesses",
    "image_core": "ClassicalFPP.imageMultiplicityEquivOfSemisimple",
    "weak_range_core": "ClassicalFPP.inWeaklyGoodRange_of_goodRange",
}


def node_key(node_id):
    prefix, sep, name = node_id.partition(".")
    if prefix != "classical_fpp" or not sep:
        raise ValueError(f"Unknown blueprint node identifier {node_id!r}")
    numbered = re.fullmatch(r"result_(\d+|[a-z])_(\d+[a-z]?)", name)
    if numbered:
        return numbered[1].upper() + "." + numbered[2]
    return name


def report_links(text, source, root):
    """Turn a reference to another result into a link within this same file."""
    text = NODE_REF.sub(lambda m: f"[{m[2]}](#result-{node_key(m[1])})", text)

    def link(match):
        label, href = match.groups()
        uri = urlsplit(href)
        if uri.scheme or not uri.path:
            return match[0]
        target = (source.parent / uri.path).resolve()
        section_ref = re.fullmatch(r"result-([a-z0-9]+)-(\d+[a-z]?)", uri.fragment)
        if section_ref and target.parent.name == "paper":
            return f"[{label}](#result-{section_ref[1].upper()}.{section_ref[2]})"
        if target.parent.name == "ClassicalFPP.Foundations" and target.suffix == ".md":
            return f"[{label}](#result-{target.stem})"
        href = target.relative_to(root).as_posix()
        if uri.fragment:
            href += "#" + uri.fragment
        return f"[{label}]({href})"

    return LINK.sub(link, text)


def read_catalogue(root):
    """Return the result rows, chapter titles, and intended main Lean statement."""
    root = Path(root).resolve()
    knowledge = root / "docs" / "knowledge"
    paper = knowledge / "paper"
    registry = json.loads((paper / "status.json").read_text(encoding="utf-8"))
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
        if not re.fullmatch(r"\d+|[A-Z]", path.stem):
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
                match = re.search(r"^~~~lean\n(.*?)^~~~\s*$", contents, re.M | re.S)
                if not match:
                    raise ValueError("The intended Lean statement is missing from Theorem 1.1.")
                signature = match[1].strip()
    if entries.keys() != registry.keys() or not signature:
        raise ValueError("The numbered paper results and their status registry disagree.")

    # The foundation index orders prerequisites before the propositions that use them.
    foundations = (knowledge / "foundations.md").read_text(encoding="utf-8")
    chapters["foundations"] = foundations.splitlines()[0].removeprefix("# ")
    foundation_keys = [Path(m[2]).stem for m in LINK.finditer(foundations)
                       if "ClassicalFPP.Foundations/" in m[2]]
    order = list(entries) + foundation_keys
    if len(order) != len(nodes) or set(order) != nodes.keys():
        raise ValueError("The paper chapters and foundations index do not cover every blueprint node.")

    rows = []
    for key in order:
        meta, body, node_path = nodes[key]
        numbered = key in entries
        kind, title, contents, source = entries.get(
            key, (meta["kind"].capitalize(), meta["title"], body, node_path)
        )
        parts = CONTENT.search(contents)
        if not parts:
            raise ValueError(f"Expected a statement, proof plan and verification note in {source} ({key}).")
        steps = re.split(r"^\d+\.\s+", parts["plan"].strip(), flags=re.M)
        if len(steps) < 2 or steps[0].strip():
            raise ValueError(f"Expected numbered proof steps in {source} ({key}).")
        checked = meta["status"] in {"formalized", "proved"}
        lean = meta.get("lean", {})
        declarations = lean.get("declarations", [])
        if checked:
            target = PRIMARY.get(key, declarations[-1])
            if target not in declarations:
                raise ValueError(f"Primary result {target} is missing from the declarations for {key}.")
            target = target.removeprefix("ClassicalFPP.")
        else:
            target_match = TARGET.search(contents)
            if not target_match:
                raise ValueError(f"Could not find the proposed Lean name for {key}.")
            target = target_match[1]
        uses = [node_key(s) for s in meta["uses"]]
        if numbered:
            status = registry[key]
            paper_uses = set(status["depends_on"]) | {node_key(s) for s in status["foundation_nodes"]}
            if key not in map(node_key, status["nodes"]) or set(uses) != paper_uses:
                raise ValueError(f"Paper status and blueprint node dependencies disagree for {key}.")
        locator = meta["source"]["spans"][0]["locator"]
        pages = re.match(r"pp?\.\s*([0-9–,\s-]+)", locator)
        rows.append({
            "key": key, "kind": kind, "title": title, "target": target,
            "statement": report_links(parts["statement"].strip(), source, root),
            "plan": [report_links(s.strip(), source, root) for s in steps[1:]],
            "check": report_links(parts["check"].strip(), source, root), "uses": uses,
            "pages": pages[1].rstrip(" ,") if pages else locator,
            "checked": checked, "declarations": declarations, "modules": lean.get("modules", []),
            "coverage": registry[key]["coverage"] if numbered else meta["status"],
            "source": source.relative_to(root).as_posix()
                      + ("#result-" + key.lower().replace(".", "-") if numbered else ""),
            "node_source": node_path.relative_to(root).as_posix(),
        })
    for row in rows:
        if missing := set(row["uses"]).difference(nodes):
            raise ValueError(f"Unknown prerequisites for {row['key']}: {sorted(missing)}")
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
        for passage in (row["title"], row["statement"], *row["plan"], row["check"]):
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
