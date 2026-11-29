"""Typeset the revised passages into the corrected 43-page manuscript.

Usage: python build.py [destination.pdf]
Requires PyMuPDF and a pdflatex installation with Latin Modern and AMS fonts.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from argparse import ArgumentParser
import os
import subprocess

import fitz


def build(output):
    source = Path(__file__).resolve().parent
    with TemporaryDirectory() as folder:
        work = Path(folder)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1795924800", FORCE_SOURCE_DATE="1")
        subprocess.run(["pdflatex", "-interaction=batchmode", "-halt-on-error",
                        str(source / "revisions.tex")], cwd=work, check=True, env=env)
        log = (work / "revisions.log").read_text(encoding="utf8", errors="replace")
        if "Overfull \\hbox" in log:
            raise ValueError("A revised line exceeds its measure; inspect revisions.tex.")
        with fitz.open(source / "unchanged-material.pdf") as paper, fitz.open(work / "revisions.pdf") as lines:
            locations = (work / "revisions.lines").read_text().splitlines()
            assert len(locations) == len(lines)
            for line in locations:
                idx, page, x, y, width = map(float, line.split())
                target = paper[int(page) - 1]
                target.show_pdf_page(fitz.Rect(x, y-18, x+width, y+11), lines, int(idx)-1,
                                     keep_proportion=False)
            # The first reference replaces a citation on the same page, and
            # the second is the weak-range irreducibility theorem used in 4.3.
            for n, expected_y in [(3,602.09), (12,245.46)]:
                p = paper[n-1]
                boxes = [b for b in p.search_for("[5,") if abs(b.y1-expected_y)<5]
                if len(boxes) != 1:
                    raise ValueError(f"Cannot locate Knapp–Vogan citation on page {n}")
                # insert_link for LINK_GOTO uses top-left page coordinates.
                # Resolve the named destination through the PDF's name tree.
                dst = paper.resolve_names()["cite.KV"]
                dest_point = fitz.Point(dst["to"]) * paper[dst["page"]].transformation_matrix
                p.insert_link({"kind":fitz.LINK_GOTO, "from":boxes[0],
                               "page":dst["page"], "to":dest_point})
            metadata = paper.metadata
            metadata["subject"] = "Weakly good range edition, 29 November 2026"
            paper.set_metadata(metadata)
            tmp = work / "complete.pdf"
            paper.save(tmp, garbage=4, deflate=True, no_new_id=True)
            output.write_bytes(tmp.read_bytes())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=Path("FPP_Classical_Corrected_Proofs.pdf"))
    build(parser.parse_args().output)
