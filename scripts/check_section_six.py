"""Check Section 6 using the available ABPTV and mathlib libraries."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8")

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MODULES = [
    "SectionSixContents", "SectionSixLattice", "SectionSixProjection", "SectionSixTransfer",
    "SectionSixRootGeometry",
    "SectionSixCoordinateReflections",
    "SectionSixCoordinateCoroots",
    "SectionSixInvariantMetric",
    "SectionSixMetricProjection",
    "SectionSixRankTwoMetric",
    "SectionSixInvariantCartanProjection",
    "SectionSixActualMetricProjection",
    "SectionSixInvariantContents",
    "SectionSixMatrixWeights",
    "SectionSixCompactCoordinates",
    "SectionSixCompactRoots",
    "SectionSixCompactRho",
    "SectionSixCompactRootCoordinates",
    "SectionSixCompactDiagonals",
    "SectionSixStandardCompactCartan",
    "SectionSixStandardCompactCoordinates",
    "SectionSixStandardCompactRoots",
    "SectionSixComplexRootSums",
    "SectionSixComplexPositiveRows",
    "SectionSixOriginalCompactRho",
    "SectionSixStandardCompactPositive",
    "SectionSixOriginalCompactSites",
    "SectionSixCompactCentralizerSupport",
    "SectionSixCompactCentralizerAbelian",
    "SectionSixOriginalFullCartan",
    "SectionSixFullCartanMatrixCoordinates",
    "SectionSixOriginalFullCoordinates",
    "SectionSixOriginalFullBasis",
    "SectionSixOriginalRootRestriction",
    "SectionSixFullRootDifferences",
    "SectionSixNonOddFullRoots",
    "SectionSixOddPairing",
    "SectionSixOddFullRoots",
    "SectionSixOriginalFullRoots",
    "SectionSixNonnegativePositiveRows",
    "SectionSixSignedRootCoordinates",
    "SectionSixOriginalFullRho",
    "SectionSixOriginalPositiveRoots",
    "SectionSixRealCompactCartan",
    "SectionSixRealWeightCoordinates",
    "SectionSixOriginalWeightComparison",
    "SectionSixComplexReflections",
    "SectionSixComplexCoroots",
    "SectionSixComplexInvariantGram",
    "SectionSixOriginalInvariantGram",
    "SectionSixOriginalCoordinateMetric",
    "SectionSixOriginalRootCoordinates",
    "SectionSixRestrictedRootSets",
    "SectionSixRestrictedPositiveRoots",
    "SectionSixCoordinateProjectionTransfer",
    "SectionSixSignedCoordinateProjection",
    "SectionSixCompactOrderRho",
    "SectionSixOriginalCompactOrderRho",
    "SectionSixSignedWeightCoordinates",
    "SectionSixSignedSiteProjection",
    "SectionSixOriginalCoordinateRho",
    "SectionSixOriginalShortLongContents",
    "SectionSixTypeDLastSign",
    "SectionSixLongMetricComparison",
    "SectionSixTypeDSiteProjection",
    "SectionSixOriginalEvenEvenContents",
    "SectionSixOriginalContentFormula",
    "SectionSixNoncompactRectangle",
    "SectionSixRectangleTrace",
    "SectionSixBottomLayerTrace",
    "SectionSixOriginalNilradicalTrace",
    "SectionSixPlaneShiftCounts",
    "SectionSixOriginalPositiveIntervalShift",
    "SectionSixUnitaryNilradicalTrace",
    "SectionSixUnitaryPlaneShifts",
    "SectionSixUnitaryNilradical",
    "SectionSixOriginalUnitaryInducingComparison",
    "SectionSixOriginalInducingCoordinates",
    "SectionSixSplitRho",
    "SectionSixUnitarySplitTorus",
    "SectionSixSplitCharacters",
    "SectionSixOriginalSplitLevi",
    "SectionSixOriginalUnitarySplitLevi",
    "SectionSixUnitaryGroupTopology",
    "SectionSixBlockGroupTopology",
    "SectionSixSignatureGroupTopology",
    "SectionSixCompactUnitaryPaths",
    "SectionSixUnitaryPolar",
    "SectionSixPositiveUnitaryPaths",
    "SectionSixIndefiniteUnitaryPaths",
    "SectionSixSignatureUnitaryConnected",
    "SectionSixUnitaryRealForm",
    "SectionSixUnitaryComplexification",
    "SectionSixOriginalUnitaryAction",
    "SectionSixOriginalUnitaryRealAction",
    "SectionSixCompactUnitaryCoordinates",
    "SectionSixCompactUnitaryDefining",
    "SectionSixCompactUnitaryRealPoints",
    "SectionSixCompactUnitaryPair",
    "SectionSixCompactUnitaryPointImage",
    "SectionSixOriginalCoefficientCharacters",
    "SectionSixOriginalCoefficientApplication",
    "SectionSixSpinVacuum",
    "SectionSixRealSpinPolarization",
    "SectionSixSpinUnitaryPullback",
    "SectionSixSpinUnitaryExterior",
    "SectionSixSpinChevalleyPairing",
    "SectionSixSpinHalfDeterminant",
    "SectionSixSpinSplitCharacter",
    "SectionSixSpinCompactCharacter",
    "SectionSixCliffordUnitaryLift",
    "SectionSixCliffordLiftNorm",
    "SectionSixComplexSpinLift",
    "SectionSixCliffordRealStructure",
    "SectionSixCliffordRealDescent",
    "SectionSixPolarizedRealStructure",
    "SectionSixSpinLiftCoordinates",
    "SectionSixSpinVacuumTopDuality",
    "SectionSixUnitaryCliffordReality",
    "SectionSixRealSpinLift",
    "SectionSixOriginalUnitarySpinCover",
    "SectionSixGenuineInducingDescent",
    "SectionSixInducingCompactExponents",
    "SectionSixNormalizedBorelCharacter",
    "SectionSixBorelCompactCharacter",
    "SectionSixBorelCompactWeights",
    "SectionSixBorelCharacterTangent",
    "SectionSixBorelCharacterCovariance",
    "SectionSixCanonicalInducingCoefficient",
    "SectionSixUnitaryDefiningComodule",
    "SectionSixUnitaryDefiningPair",
    "SectionSixOriginalLeviComplexification",
    "SectionSixOriginalLeviProduct",
    "SectionSixOriginalLeviRepresentation",
    "SectionSixOriginalLeviFactorCoordinates",
    "SectionSixRootChambers",
    "SectionSixMatrixRho",
    "SectionSixRootProjection",
    "SectionSixDegenerateChambers",
    "SectionSixUnitaryCentralizer",
    "SectionSixWeightedUnitary",
    "SectionSixUnitaryBlocks",
    "SectionSixUnitaryGroups",
    "SectionSixUnitaryGroupBlocks",
    "SectionSixRealificationDeterminant",
    "SectionSixZeroRotation",
    "SectionSixZeroCentralizer",
    "SectionSixCentralizerReindex",
    "SectionSixFullCentralizer",
    "SectionSixRotationLevels",
    "SectionSixSignatureLevels",
    "SectionSixSignatureCentralizer",
    "SectionSixSpecialCentralizer",
    "SectionSixResidual", "SectionSixSites", "SectionSixOriginalContents", "SectionSixPairing",
    "SectionSixUnmatched", "SectionSixNilradical", "SectionSixPairedBasis",
    "SectionSixMatrixCongruence", "SectionSixOrthogonalBasis",
    "SectionSixCompactGrading",
    "SectionSixMatrixParts", "SectionSixComplexification",
    "SectionSixPositiveRoots", "SectionSixResidualTrace", "SectionSixShift", "SectionSixCoordinates",
    "SectionSixSignatureCoordinates", "SectionSixCutoffShift",
    "SectionSixBlocks", "SectionSixAxisCharacters", "SectionSixAxisExterior", "SectionSixHodge",
    "SectionSixExtremalRestriction",
    "SectionSixLeviRestriction",
    "SectionSixOrthogonalRestriction",
    "SectionSixResidualRestriction",
    "SectionSixResidualCoordinates",
    "SectionSixResidualRoots",
    "SectionSixResidualHighest",
    "SectionSixHighestEmbedding",
    "SectionSixOrderedPairing",
    "SectionSixExterior", "SectionSixSphere", "SectionSixDeformation", "SectionSixGap", "SectionSix",
]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("modules", nargs="*", default=MODULES)
    parser.add_argument("--upstream", type=Path,
                        default=next((LEAN / p["dir"]).resolve() for p in json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))["packages"] if p["name"] == "LanglandsLean"))
    parser.add_argument("--axioms", action="store_true")
    args = parser.parse_args()
    if unknown := set(args.modules) - set(MODULES):
        parser.error(f"Unknown Section 6 modules: {sorted(unknown)}")
    upstream = args.upstream.resolve()
    paths = [LEAN / ".lake/build/lib/lean", upstream / ".lake/build/lib/lean",
             upstream / "vendor/lie-integration/.lake/build/lib/lean"]
    for packages in (LEAN / ".lake/packages", upstream / ".lake/packages"):
        if packages.is_dir():
            paths += sorted(p / ".lake/build/lib/lean" for p in packages.iterdir()
                            if p.is_dir() and p.name != "LanglandsLean")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    reports = ROOT / "tmp/section-six-checks"
    reports.mkdir(parents=True, exist_ok=True)
    for module in args.modules:
        source = LEAN / "ClassicalFPP" / f"{module}.lean"
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        output = LEAN / ".lake/build/lib/lean/ClassicalFPP" / f"{module}.olean"
        result = subprocess.run(["lean", "-j", "2", str(source), "-o", str(output)],
                                cwd=LEAN, env=env, capture_output=True, encoding="utf-8")
        (reports / f"{module}.log").write_text(result.stdout + result.stderr, encoding="utf-8")
        report = dict(module=f"ClassicalFPP.{module}", exit_code=result.returncode,
                      source_sha256=digest,
                      source_unchanged=digest == hashlib.sha256(source.read_bytes()).hexdigest())
        (reports / f"{module}.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report), flush=True)
        if result.returncode or not report["source_unchanged"]:
            print(result.stdout + result.stderr, flush=True)
            raise SystemExit(result.returncode or 1)
    if args.axioms:
        names = []
        for module in MODULES:
            source = LEAN / "ClassicalFPP" / f"{module}.lean"
            names += re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|def|abbrev|instance) (\w+)",
                                source.read_text(encoding="utf-8"), re.M)
        source = reports / "Axioms.lean"
        source.write_text("\n".join(f"import ClassicalFPP.{m}" for m in MODULES) + "\n\n" +
                          "\n".join(f"#print axioms ClassicalFPP.SectionSix.{n}" for n in names) + "\n",
                          encoding="utf-8")
        result = subprocess.run(["lean", "-j", "2", str(source)], cwd=LEAN, env=env,
                                capture_output=True, encoding="utf-8")
        text = result.stdout + result.stderr
        (reports / "axioms.log").write_text(text, encoding="utf-8")
        axioms = sorted({a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text, re.S)
                         for a in block.split(",") if a.strip()})
        report = dict(exit_code=result.returncode, declarations_checked=len(names), axioms=axioms,
                      sorryAx="sorryAx" in text)
        (reports / "axioms.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report), flush=True)
        if result.returncode or report["sorryAx"] or set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            print(text, flush=True)
            raise SystemExit(1)
        module_reports = [json.loads((reports / f"{m}.json").read_text()) for m in MODULES]
        current = all(r["exit_code"] == 0 and r["source_unchanged"] and
                      r["source_sha256"] == hashlib.sha256(
                          (LEAN / "ClassicalFPP" / f"{m}.lean").read_bytes()).hexdigest()
                      for m, r in zip(MODULES, module_reports))
        verification = dict(modules=module_reports, all_sources_current=current, axiom_report=report)
        (reports / "verification.json").write_text(json.dumps(verification, indent=2) + "\n")
        if not current:
            raise SystemExit("Some Section 6 sources require a current successful check.")


if __name__ == "__main__":
    main()
