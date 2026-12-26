"""Check the sources and axioms of Theorem 2.3 in Lean 4.33.0."""
from argparse import ArgumentParser
from collections import Counter
from tempfile import TemporaryDirectory
import sys
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def check_sources(record):
    for name, expected in record["sources"].items():
        path = ROOT / name
        if not path.is_file() or digest(path) != expected:
            raise SystemExit(f"Missing or changed source: {name}")
    vendor = ROOT / "vendor" / "ABPTV"
    inventory = json.loads((vendor / "SOURCES.json").read_text(encoding="utf-8"))
    for name, expected in inventory["sources"].items():
        path = vendor / name
        if not path.is_file() or digest(path) != expected:
            raise SystemExit(f"Missing or changed ABPTV source: {name}")
    print(f'Checked {len(record["sources"])} recorded files and '
          f'{len(inventory["sources"])} entries in the ABPTV inventory.', flush=True)


def check_lean(record, build):
    if build:
        subprocess.run(["lake", "build", *record["targets"]], cwd=ROOT, check=True)
    data = subprocess.run(
        ["lake", "env", "lean", "--trust=0", "verification/Theorem23.lean"],
        cwd=ROOT, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(data.stdout, end="")
    data.check_returncode()
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data.stdout)
    actual = {n: sorted(i.strip() for i in s.split(",") if i.strip()) for n, s in found}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", data.stdout):
        actual[name] = []
    if actual != record["axioms"]:
        raise SystemExit("The declarations or their axioms differ from the verified list.")
    if any(set(a) - {"propext", "Classical.choice", "Quot.sound"} for a in actual.values()):
        raise SystemExit("Unexpected axiom.")
    print(f"Verified the axioms of {len(actual)} declarations.")


def module_paths():
    output = subprocess.check_output(
        ["lake", "env", sys.executable, "-c",
         "import json, os; print(json.dumps(os.environ['LEAN_PATH'].split(os.pathsep)))"],
        cwd=ROOT, encoding="utf-8",
    )
    return [(ROOT / p).resolve() for p in json.loads(output.strip().splitlines()[-1]) if p]


def prepare_replay(record, paths, dest):
    files = (HERE / "ReplayModules.tsv").read_text(encoding="utf-8").splitlines()
    seen = set()
    groups = Counter()
    manifest = []
    for line in files:
        tag, name, children = line.split("\t")
        if name in seen or (children and set(children.split(",")) - seen):
            raise SystemExit(f"Incorrect import order at {name}")
        seen.add(name)
        groups[tag] += 1
        source = Path(*name.split("."))
        obj = source.with_suffix(".olean")
        path = next((p / obj for p in paths if (p / obj).is_file()), None)
        if path is None:
            raise SystemExit(f"Missing compiled module {name}")
        manifest.append("\t".join((tag, name, str(path), children)))
    if dict(groups) != record["modules"]["including_supplements"]:
        raise SystemExit("The lists of compiled modules and sources differ.")
    (dest / "plan.tsv").write_bytes(("\n".join(manifest) + "\n").encode("utf-8"))
    (dest / "roots.txt").write_bytes(("\n".join(record["replay"]["roots"]) + "\n").encode("utf-8"))


def replay(record):
    """Recheck the transitive dependencies of the listed declarations in the Lean kernel."""
    with TemporaryDirectory(prefix="theorem23-") as folder:
        path = Path(folder)
        prepare_replay(record, module_paths(), path)
        subprocess.run(
            ["lake", "env", "lean", "-j2", "--trust=0", "--run",
             "verification/Replay.lean", str(path), "focus"],
            cwd=ROOT, check=True,
        )


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    options = cli.add_mutually_exclusive_group()
    options.add_argument("--sources-only", action="store_true", help="check source digests only")
    options.add_argument("--no-build", action="store_true", help="use existing Lean build outputs")
    cli.add_argument("--replay", action="store_true", help="also recheck proofs in the Lean kernel")
    opt = cli.parse_args()
    if opt.sources_only and opt.replay:
        cli.error("--replay needs the compiled modules")
    record = json.loads((HERE / "Theorem23.json").read_text(encoding="utf-8"))
    check_sources(record)
    if not opt.sources_only:
        check_lean(record, not opt.no_build)
        if opt.replay:
            replay(record)
