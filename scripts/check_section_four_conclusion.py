"""Check the Section 4 conclusion and its dependence on external theorems.

By default build the chapter with Lake. With --library, use previously
compiled libraries in the order given, earlier ones taking precedence.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1] / "lean"
BUILD = Path(".lake/build/lib/lean")
RESULTS = "ClassicalFPP.SectionFourResults"
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {
    "positive_relative_lowest_scalar", "positive_split_intertwiner",
    "split_compact_restriction_quotient", "unitary_induction_commutant",
    "SplitFlagSeries.normalized_standard_integrals",
}
DECLARATIONS = """
native_absolute_gap original_positive_of_not_indefinite original_first_level_of_pair_signs
original_lemma42 original_proposition43 original_lemma44 original_proposition45
original_proposition45_at_cut holomorphic_series RealFineSupport.lineShift_eq
RealFineSupport.central_profile RealFineSupport.discrete_parameters RealFineSupport.ordinary_parameters
SymplecticParameterLaws.stages SymplecticParameterLaws.character
central_ordinary_presentation selectedLines_parameters
fineParameters_chain_bound prescribed_enlarged_normalization prescribed_factors_from_selected_projection
extend_prescribed_quotient enlarged_prescribed_intertwiners enlarged_langlands_family
original_proposition410 plateau_deformation oriented_enlarged_induction enlarged_induction
selectedMovingLines_of_proposition45 original_sectionFourConclusion sectionFourConclusion
""".split()


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, action="append", default=[])
    libraries = parser.parse_args().library
    if not libraries:
        subprocess.run(["lake", "build", RESULTS], cwd=ROOT, check=True)
    with TemporaryDirectory(dir=ROOT / ".lake") as folder:
        audit = Path(folder) / "ConclusionAxioms.lean"
        audit.write_text(f"import {RESULTS}\nopen ClassicalFPP.SectionFour\n"
                         "#check original_sectionFourConclusion\n#check sectionFourConclusion\n"
                         "#check enlarged_induction\n" +
                         "".join(f"#print axioms {name}\n" for name in DECLARATIONS), encoding="utf-8")
        command, env = ["lake", "env", "lean", "-j1"], os.environ.copy()
        if libraries:
            arts = {}
            for path in libraries:
                base = path.resolve() / "ClassicalFPP"
                if not base.is_dir():
                    parser.error(f"Missing library {base}")
                for tree in ("ClassicalFPP", "SharedGK", "AlgebraicFPP"):
                    for f in (path / tree).rglob("*.olean"):
                        module = ".".join(f.relative_to(path).with_suffix("").parts)
                        arts.setdefault(module, [[str(f.resolve())], []])
            setup = audit.with_suffix(".json")
            setup.write_text(json.dumps(dict(name="ClassicalFPP.ConclusionAxioms", isModule=False,
                                              importArts=arts, dynlibs=[], plugins=[], options={})),
                             encoding="utf-8")
            manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
            roots = [ROOT, *((ROOT / p["dir"]).resolve() for p in manifest["packages"]
                              if p["type"] == "path")]
            env["LEAN_PATH"] = os.pathsep.join(str(r / BUILD) for r in roots if (r / BUILD).is_dir())
            command = ["lean", "-j1", "--setup", str(setup)]
        result = subprocess.run([*command, str(audit)], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(result.stdout)
    result.check_returncode()
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    if len(groups) != len(DECLARATIONS):
        raise SystemExit("Incomplete axiom report")
    for name, group in zip(DECLARATIONS, groups):
        unexpected = set(map(str.strip, group.split(","))) - FOUNDATIONS - EXTERNAL
        if unexpected:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(unexpected)}")
    if re.search(r"\b(hplateau|htrivial|MatchesZeroBlock|PlateauInduction)\b", result.stdout):
        raise SystemExit("A former realization hypothesis remains in the exported types")


if __name__ == "__main__":
    main()
