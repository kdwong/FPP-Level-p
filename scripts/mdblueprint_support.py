"""Narrow compatibility corrections for the project's mdblueprint checkout."""

from __future__ import annotations

import re
from functools import wraps


_DISPLAY = re.compile(r"^```math\n(.+?)\n```$", re.M | re.S)


def display_math_for_blueprint(text: str) -> str:
    """Use the local reader's display delimiters without changing the TeX."""
    return _DISPLAY.sub(lambda m: "$$\n" + m[1] + "\n$$", text)


def install_display_math_support() -> None:
    """Pass the same formulas to mdblueprint's checker and HTML renderer."""
    from tools.knowledge import parser

    original = parser.parse_node

    @wraps(original)
    def parse_node(text, file_path=None):
        return original(display_math_for_blueprint(text), file_path=file_path)

    parser.parse_node = parse_node


_IDENTIFIER = r"(?:[^\W\d]|_)[\w'\u2032]*"
_EXPLICIT_UNIVERSE_HEAD = re.compile(
    rf"(?P<name>{_IDENTIFIER}(?:\.{_IDENTIFIER})*)"
    rf"\.\{{\s*{_IDENTIFIER}(?:\s*,\s*{_IDENTIFIER})*\s*\}}(?=\s|:|$)"
)


def install_lean_index_compatibility() -> None:
    """Recognize named declaration universes without modifying Lean sources.

    The existing extractor remains authoritative whenever it recognizes a
    declaration. The fallback removes only an explicit list of universe names
    immediately following a named declaration head, then retries that same
    extractor. No diagnostic, declaration, or verification status is suppressed.
    """
    from tools.knowledge import lean_index

    original = lean_index._extract_decl_name
    if getattr(original, "_fpp_explicit_universes", False):
        return

    def extract(line: str) -> tuple[str, str] | None:
        result = original(line)
        if result is not None:
            return result
        stripped = lean_index._ATTRIBUTE_PREFIX_RE.sub("", line.lstrip())
        keyword = lean_index.DECL_KEYWORDS.match(stripped)
        if keyword is None:
            return None
        suffix = _EXPLICIT_UNIVERSE_HEAD.match(stripped, keyword.end())
        if suffix is None:
            return None
        normalized = stripped[:keyword.end()] + suffix["name"] + stripped[suffix.end():]
        return original(normalized)

    extract._fpp_explicit_universes = True
    lean_index._extract_decl_name = extract
