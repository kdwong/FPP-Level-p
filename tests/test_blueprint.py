"""Checks on the manuscript, the numbered results and their formal sources."""
from collections import Counter
import csv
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
VERIFICATION = ROOT / "lean/verification"
GENUINE = ["PlaneInductionTheorems", "SplitOrdinaryCorrespondence", "FinePrincipalIntegrals"]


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
            if n == "2.4":
                self.assertEqual(r["status"], "paper-input")
            if n in ("1.1", "10.2"):
                self.assertEqual(r["status"], "proved-conditionally")
                self.assertEqual(r["hypotheses"], GENUINE)
                self.assertEqual(set(r["admissions"]), set(admissions) - {"real_two_correspondence"})

    def test_lean_assumptions(self):
        """Compare the catalogue with the printed Lean types and axiom reports."""
        catalogue = read_admissions(KNOWLEDGE)
        printed = re.findall(r"^axiom (\S+)", read(VERIFICATION / "axiom-statements.txt"), re.M)
        self.assertEqual(len(printed), 19)
        self.assertCountEqual(printed, [a["declaration"] for a in catalogue.values()])
        headings = re.findall(r"^#+ (.*)$", read(PAPER / "admissions.md"), re.M)
        anchors = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
        self.assertTrue({a["anchor"] for a in catalogue.values()} <= anchors)

        logical = {"propext", "Classical.choice", "Quot.sound"}
        raw = read(VERIFICATION / "dependencies.txt")
        report = {name: {a.strip() for a in axioms.split(",")} - logical for name, axioms in
                  re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", raw, re.M)}
        index = csv.DictReader(read(VERIFICATION / "theorems.tsv").splitlines(), delimiter="\t")
        for row in index:
            self.assertEqual(report[row["theorem"]], set(filter(None, row["assumptions"].split(", "))))
            self.assertTrue(report[row["theorem"]] <= set(printed))
            self.assertTrue(raw.splitlines()[int(row["dependency_line"]) - 1].startswith(
                "'" + row["theorem"] + "'"))
        statements = read(VERIFICATION / "theorem-statements.txt")
        for name in ("theorem11_of_genuine_data", "corollary102_of_genuine_data"):
            text = statements.split("ClassicalFPP.ABPTV." + name + " ", 1)[1].split("\nClassicalFPP.", 1)[0]
            self.assertEqual(re.findall(r"ClassicalFPP\.SectionSeven\.(\w+)", text), GENUINE)
        expected = {
            "1.1": ["ABPTV.theorem11_of_genuine_data"],
            "6.4": ["SectionSix.integral_projection"],
            "9.1": ["SectionNine.lemma91_real", "SectionNine.lemma91_quaternionic", "SectionNine.lemma91_complex"],
            "9.2": ["ABPTV.proposition92_real_prescribed", "ABPTV.proposition92_quaternionic",
                    "ABPTV.proposition92_real_two"],
            "10.2": ["ABPTV.corollary102_of_genuine_data"],
        }
        records = {r["number"]: r for r in self.results}
        for n, names in expected.items():
            used = set().union(*(report["ClassicalFPP." + name] for name in names))
            self.assertEqual(used, {catalogue[k]["declaration"] for k in records[n]["admissions"]}, n)
        checked = set(report) | set(record(VERIFICATION / "ClassicalCases.json")["application_axioms"])
        cases = {e["id"]: e for e in self.entries if e["id"].endswith("_case")}
        for section in range(4, 10):
            entry = cases[f"classical_fpp.result_{section}_case"]
            self.assertEqual(entry["status"], "proved")
            self.assertTrue(checked.intersection(entry["declarations"]), section)

    def test_milestone_hypotheses(self):
        def open_milestones(data, paper):
            return {m["id"] for m in milestone_rows(data, paper) if not m["complete"]}

        self.assertEqual([m["id"] for m in self.progress["milestones"]], [f"M{i}" for i in range(7)])
        self.assertEqual(self.progress["milestone_hypotheses"], GENUINE)
        self.assertFalse(open_milestones(self.progress, self.results))
        for omitted in GENUINE:
            granted = [h for h in GENUINE if h != omitted]
            data = {**self.progress, "milestone_hypotheses": granted}
            self.assertEqual(open_milestones(data, self.results), {"M4", "M6"})
        applications = {r["number"] for r in self.results if r["status"] == "proved-application"}
        self.assertEqual(len(applications), 13)
        self.assertEqual(applications, {n for m in self.progress["milestones"] for n in m.get("applications", {})})
        for milestone in self.progress["milestones"]:
            for n, required in milestone.get("applications", {}).items():
                for change in ({"nodes": []}, {"status": "partial"}):
                    paper = [{**r, **change} if r["number"] == n else r for r in self.results]
                    self.assertIn(milestone["id"], open_milestones(self.progress, paper), n)
                for missing in required:
                    evidence = [{"status": "proved", "declarations": [s for s in required if s != missing]}]
                    paper = [{**r, "nodes": evidence} if r["number"] == n else r for r in self.results]
                    self.assertIn(milestone["id"], open_milestones(self.progress, paper), missing)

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
        by_target = {f"../../../{path}#L{line}": name for name, (path, line) in locations.items()}
        by_result = {f'{r["source"].name}#L{r["line"]}': r["name"] for r in self.results}
        for src in PAPER.glob("[0-9][0-9].md"):
            text = read(src)
            self.assertFalse(set(re.findall(r"\[\[lean:([^|\]]+)", text)) - locations.keys())
            self.assertFalse(set(re.findall(r"\[\[result:([^|\]]+)", text)) - self.references["witnesses"].keys())
            for label, dst in re.findall(r"\[`([^`]+)`\]\((\.\./\.\./\.\./lean/[^)]+\.lean#L\d+)\)", text):
                self.assertTrue(("." + by_target[dst]).endswith("." + label), (src, label, by_target[dst]))
            for label, dst in re.findall(r"\[([^\]\n]+)\]\((\d{2}\.md#L\d+)\)", text):
                self.assertIn(dst, by_result, src)
                if re.fullmatch(r"\w+ \d+\.\d+", label):
                    self.assertEqual(label, by_result[dst], src)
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
            self.assertNotIn(r"\begin{gathered}", text, file)
            self.assertNotIn(r"\operatorname", text, file)
            if "```math" in text:
                converted = display_math_for_blueprint(text)
                self.assertNotIn("```math", converted, file)
                self.assertEqual(converted.count("$$"), 2 * text.count("```math"), file)

    def test_local_links(self):
        failures = []
        for file in documents():
            text = read(file)
            if "ClassicalFPP" in file.as_posix():
                for label, target, line in re.findall(r"\[`([^`\]]+)`\]\(([^)\s]+\.lean)#L(\d+)\)", text):
                    if urlsplit(target).netloc:
                        continue
                    source = (file.parent / unquote(target)).resolve()
                    self.assertIn(label.rsplit(".", 1)[-1], read(source).splitlines()[int(line) - 1],
                                  f"{file.name} links {label} to {source.name} line {line}")
            for raw in re.findall(r"\]\(([^)\s]+)\)", text):
                target = urlsplit(unquote(raw))
                if target.scheme or target.netloc:
                    continue
                dest = (file.parent / target.path).resolve() if target.path else file
                if not dest.is_relative_to(ROOT) or not dest.exists():
                    failures.append(f"{file.relative_to(ROOT)} -> {raw}")
                elif lines := re.fullmatch(r"L(\d+)(?:-L(\d+))?", target.fragment):
                    if not 1 <= int(lines[1]) <= int(lines[2] or lines[1]) <= len(read(dest).splitlines()):
                        failures.append(f"{file.relative_to(ROOT)} -> {raw}")
                elif target.fragment.startswith("page="):
                    self.assertEqual(dest.name, "FPP_Classical.pdf")
                    self.assertTrue(1 <= int(target.fragment[5:]) <= 70)
        self.assertEqual([], failures, "\n".join(failures))


if __name__ == "__main__":
    unittest.main()
