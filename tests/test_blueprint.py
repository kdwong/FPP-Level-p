"""Checks on the manuscript, the numbered results and their formal sources."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import unittest
from urllib.parse import unquote, urlsplit

from scripts.mdblueprint_support import display_math_for_blueprint
from scripts.update_progress import milestone_rows, read_entries
from scripts.paper_status import read_admissions, read_paper_results

ROOT = Path(__file__).resolve().parents[1]
KNOWLEDGE = ROOT / "docs/knowledge"
PAPER = KNOWLEDGE / "paper"


def read(file):
    return file.read_text(encoding="utf-8-sig")


def record(file):
    return json.loads(read(file))


def documents():
    yield from ROOT.glob("*.md")
    yield from (ROOT / "docs").rglob("*.md")
    yield from (ROOT / "paper").glob("*.md")
    yield from (ROOT / "lean").glob("*.md")
    for folder in ("SharedGK", "CohomologicalInduction", "verification"):
        yield from (ROOT / "lean" / folder).glob("*.md")
    yield from (ROOT / "lean/SharedGK").glob("*/*.md")


class Paper(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.progress = record(ROOT / "docs/progress.json")
        cls.entries, _, cls.digest = read_entries(ROOT)
        cls.results = read_paper_results(KNOWLEDGE, {e["id"]: e for e in cls.entries})
        cls.references = record(PAPER / "lean-dependencies.json")

    def test_manuscript(self):
        source = self.progress["manuscript"]
        self.assertEqual(source["pages"], 70)
        self.assertEqual(source["path"], "paper/FPP_Classical.pdf")
        self.assertEqual(sha256((ROOT / source["path"]).read_bytes()).hexdigest(), source["sha256"])
        self.assertEqual(sorted(x.name for x in (ROOT / "paper").glob("*.pdf")), ["FPP_Classical.pdf"])
        expected = [2, 3, 3, 4, 5, 7, 8, 14, 15, 15, 16, 16, 16, 17, 17, 17, 19,
                    21, 21, 22, 23, 24, 25, 27, 29, 29, 30, 31, 32, 34, 38, 39, 40,
                    42, 46, 48, 50, 52, 54, 58, 63, 64, 67, 69]
        self.assertEqual([r["page"] for r in self.results], expected)

    def test_coverage(self):
        records = record(PAPER / "status.json")
        self.assertEqual(len(self.results), 44)
        self.assertEqual(set(records), set(self.references["witnesses"]))
        counts = [1, 4, 12, 10, 3, 4, 5, 1, 2, 2]
        self.assertEqual([r["number"] for r in self.results],
                         [f"{i}.{j}" for i, n in enumerate(counts, 1) for j in range(1, n + 1)])
        self.assertEqual(len([e for e in self.entries if e["id"].endswith("_case") and
                              e["id"].startswith("classical_fpp.result_")]), 6)
        admissions = read_admissions(KNOWLEDGE)
        self.assertEqual(set(admissions), {a for r in self.results for a in r["admissions"]})
        for r in self.results:
            n = r["number"]
            self.assertTrue(r["note"])
            self.assertIn(r["name"], read(r["source"]).splitlines()[r["line"] - 1])
            self.assertIn(f'({r["source"].relative_to(ROOT).as_posix()}#L{r["line"]})',
                          read(ROOT / "MAIN_THEOREM_PRESERVATION.md"))
            if n == "2.3":
                self.assertEqual(r["status"], "proved")
                self.assertFalse(r["admissions"])
            if n == "1.1":
                self.assertIn(r["status"], ("partial", "not-formalized"))

    def test_progress(self):
        snapshot = self.progress["progress_snapshot"]
        self.assertEqual(snapshot["source_digest"], self.digest)
        self.assertEqual(snapshot["paper_counts"], dict(Counter(r["status"] for r in self.results)))
        readme = read(ROOT / "README.md")
        html = read(ROOT / "progress.html")
        self.assertEqual(html.count("data-paper-result="), len(self.results))
        self.assertIn(self.digest, html)
        self.assertIn('<section id="dependency-graph">', html)
        for milestone in milestone_rows(self.progress, self.results):
            check = "x" if milestone["complete"] else " "
            self.assertIn(f'- [{check}] **{milestone["id"]}** {milestone["title"]}', readme)
        for item in self.results:
            self.assertIn(f'data-paper-result="{item["number"]}" data-paper-status="{item["status"]}"', html)

    def test_lean_declarations(self):
        locations = record(PAPER / "lean-dependency-sources.json")
        self.assertEqual(set(locations), {name for row in self.references["witnesses"].values() for name in row})
        for name, (source, line) in locations.items():
            self.assertEqual(self.references["lean_files"][name], source)
            self.assertIn(name.rsplit(".", 1)[-1], read(ROOT / source).splitlines()[line - 1], name)
        for src in PAPER.glob("[0-9][0-9].md"):
            text = read(src)
            self.assertFalse(set(re.findall(r"\[\[lean:([^|\]]+)", text)) - locations.keys())
            self.assertFalse(set(re.findall(r"\[\[result:([^|\]]+)", text)) - self.references["witnesses"].keys())
        replay = record(ROOT / "lean/verification/Theorem23.json")
        roots = set(replay["statements"] + replay["additional_full_cases"])
        self.assertTrue(set(self.references["witnesses"]["2.3"]) <= roots)
        for name, path in self.references["theorem23"].items():
            self.assertIn(path[0], roots)
            self.assertEqual(path[-1], name)
        self.assertIn("Langlands.HarishChandra.GK", self.references["theorem23"])

    def test_library(self):
        self.assertIn("Knapp–Vogan", read(ROOT / "README.md"))
        library = ROOT / "lean/CohomologicalInduction"
        project = record(ROOT / "lean/lake-manifest.json")
        package = record(library / "lake-manifest.json")
        for d in package["packages"]:
            if d["type"] == "path":
                self.assertTrue((library / d["dir"] / d["configFile"]).is_file())
                d["dir"] = d["dir"].removeprefix("../")
        self.assertEqual(project["packages"], package["packages"])

    def test_proof_directory(self):
        lean = ROOT / "lean"
        library = lean / "SharedGK"
        guide = read(lean / "CohomologicalInduction.md")
        index = read(library / "README.md")
        sources = set(library.rglob("*.lean"))
        self.assertTrue(sources)
        self.assertEqual(sources, set(library.glob("*/*.lean")))
        listed = set()
        public_count = 0
        statement = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)?(?:(?:public|protected)\s+)?(?:theorem|lemma)\s+")
        for folder in {s.parent for s in sources}:
            self.assertIn(f"({folder.name}/)", index)
            self.assertIn(f"(SharedGK/{folder.name}/)", guide)
            directory = read(folder / "README.md").split("## Lean sources\n", 1)[1]
            files = re.findall(r"(?m)^\| \[[^\]]+\]\((\w+\.lean)\) \|", directory)
            self.assertCountEqual(files, [f.name for f in folder.glob("*.lean")])
            listed.update("SharedGK." + folder.name + "." + Path(f).stem for f in files)
            results = directory.split("## Lemmas and theorems\n", 1)[1]
            linked = re.findall(r"\((\w+\.lean)#L(\d+)\)", results)
            expected = [(f.name, str(n)) for f in folder.glob("*.lean")
                        for n, line in enumerate(read(f).splitlines(), 1) if statement.match(line)]
            self.assertCountEqual(linked, expected, folder.name)
            self.assertIn(f"[{len(linked)}]({folder.name}/README.md#lemmas-and-theorems)", index)
            public_count += len(linked)
        self.assertIn(f"{public_count} public lemmas and theorems", index)
        plan = read(lean / "verification/ReplayModules.tsv").splitlines()
        recorded = {line.split("\t")[1] for line in plan if line.startswith("GK\t")}
        self.assertEqual(listed | {"SharedGK"}, recorded)

    def test_library_references(self):
        lean = ROOT / "lean"
        replay = record(lean / "verification/Theorem23.json")
        locations = set()
        docs = [lean / "CohomologicalInduction.md", *(lean / "CohomologicalInduction").glob("*.md"),
                *(lean / "SharedGK").rglob("README.md")]
        for file in docs:
            for link in re.finditer(r"\[([^\]]+)\]\(([^)\s]*?)#([^)\s]+)\)", read(file)):
                text, path, anchor = link.groups()
                dest = (file.parent / path).resolve() if path else file
                if dest in docs:
                    headings = re.findall(r"(?m)^#+ (.*)$", read(dest))
                    slugs = [re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings]
                    self.assertIn(anchor, slugs, link.group())
                if dest.suffix == ".lean" and re.fullmatch(r"L\d+", anchor):
                    locations.add(f"{dest.relative_to(lean).as_posix()}#{anchor}")
                    if text.startswith("`"):
                        name = text.strip("`").rsplit(".", 1)[-1]
                        self.assertIn(name, read(dest).splitlines()[int(anchor[1:]) - 1], link.group())
        self.assertEqual(locations, set(replay["induction_directory"]))
        self.assertTrue(set(replay["induction_directory"].values()) <= set(replay["replay"]["roots"]))

    def test_display_equations(self):
        source = r"""Write
```math
[X:\tau]_K=\dim_{\mathbb C}\mathrm{Hom}_K(\tau,X).
```
"""
        self.assertEqual(display_math_for_blueprint(source),
                         source.replace("```math", "$$").replace("```", "$$"))
        for file in documents():
            text = read(file)
            self.assertNotIn("$$", text, file)
            if "```math" in text:
                converted = display_math_for_blueprint(text)
                self.assertNotIn("```math", converted, file)
                self.assertEqual(converted.count("$$"), 2 * text.count("```math"), file)

    def test_local_links(self):
        failures = []
        for file in documents():
            text = read(file)
            for raw in re.findall(r"\]\(([^)\s]+)\)", text):
                target = urlsplit(unquote(raw))
                if target.scheme or target.netloc:
                    continue
                dest = (file.parent / target.path).resolve() if target.path else file
                if not dest.is_relative_to(ROOT) or not dest.exists():
                    failures.append(f"{file.relative_to(ROOT)} -> {raw}")
                elif re.fullmatch(r"L[0-9]+", target.fragment):
                    if not 1 <= int(target.fragment[1:]) <= len(read(dest).splitlines()):
                        failures.append(f"{file.relative_to(ROOT)} -> {raw}")
                elif target.fragment.startswith("page="):
                    self.assertEqual(dest.name, "FPP_Classical.pdf")
                    self.assertTrue(1 <= int(target.fragment[5:]) <= 70)
        self.assertEqual([], failures, "\n".join(failures))


if __name__ == "__main__":
    unittest.main()
