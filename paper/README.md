# The corrected manuscript

This edition revises the 43-page corrected manuscript of 29 November 2026. The hypothesis in Theorem 1.1 excludes a proper weakly good realization. Section 2 states the alternative of irreducibility or vanishing. Section 4 treats restriction to the positive-determinant subgroup, and Section 11 treats finite central descent and products.

The original full LaTeX source was unavailable. The file `unchanged-material.pdf` preserves the supplied edition with its superseded passages removed. The file `revisions.tex` contains the editable replacement passages, including their mathematics. The page numbers and cross-references follow the supplied edition. Its original SHA-256 was `6c06e63070989e59fea15007ac4705a788c9bd648f8d212e0320ebe5fccda951`.

With Python 3, PyMuPDF and pdfLaTeX (Latin Modern and AMS fonts), run

~~~sh
python build.py FPP_Classical_Corrected_Proofs.pdf
~~~

The script reads both sources relative to its own location. The output path may be given explicitly.
