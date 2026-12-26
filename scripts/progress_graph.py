"""Render the FPP blueprint dependencies in the style of the ABPTV offline report."""

import json
import re
import subprocess
from collections import defaultdict
from html import escape
from textwrap import fill

from progress_content import STATUS_LABELS, result_status


GRAPH_CSS = """
#dependency-graph {border-top:1px solid var(--line);margin-top:20px}
.graph-tools {margin-bottom:10px;font:.85rem/1.6 Arial,Helvetica,sans-serif}
.graph-legend {display:flex;flex-wrap:wrap;gap:4px 16px;margin:0 0 8px;padding:0;list-style:none}
.graph-legend > li {display:inline-flex;align-items:center;gap:6px}
.graph-swatch {display:inline-block;width:15px;height:11px;border:1.5px solid #c76a26;border-radius:50%}
.graph-supporting {border-radius:2px;background:#e9edf2;border-color:#607488}
.graph-verified {background:#d4f1e5;border-color:#247357}
.graph-conditional-proof {background:#e9e3f6;border-color:#644791}
.graph-definition {background:#d7e8fa;border-color:#386b9b}
.graph-statement-checked {background:#fff4da;border-color:#a6751a}
.graph-external-statement {background:#dceff1;border-color:#356f79}
.graph-statement-review {background:#f8e6e7;border-color:#aa545c}
.graph-controls:not([hidden]) {display:flex;flex-wrap:wrap;align-items:center;gap:4px}
.graph-controls button,.graph-controls select {font:inherit;background:white;color:var(--ink);
  border:1px solid #b8c0bd;border-radius:4px;padding:4px 10px;cursor:pointer}
.graph-controls button:hover {background:#eaf4ed}
.graph-controls label {margin-left:10px}
.graph-controls select {max-width:min(100%,22em)}
.graph-viewport {--graph-width:min(1480px,calc(100vw - 64px));box-sizing:border-box;
  width:var(--graph-width);margin-inline:calc((100% - var(--graph-width))/2);aspect-ratio:1.7;
  min-height:360px;border:1px solid var(--line);background:white;overflow:hidden}
.graph-viewport svg {display:block;width:100%;height:100%}
.graph-viewport svg.graph-interactive {cursor:grab;touch-action:none;user-select:none}
.graph-viewport svg.graph-dragging {cursor:grabbing}
.graph-viewport .node a:hover :is(ellipse,polygon),.graph-viewport .node a:focus :is(ellipse,polygon) {
  stroke:#151c19;stroke-width:2.5}
@media (max-width:600px) {
  .graph-viewport {--graph-width:calc(100vw - 34px);min-height:360px}
  .graph-controls label {margin-left:0}
}
@media print {
  .graph-controls {display:none!important}
  .graph-viewport {width:100%;margin-inline:0;min-height:0}
}
"""


GRAPH_CONTROLS = """
(() => {
  const section = document.getElementById("dependency-graph");
  const viewport = section.querySelector(".graph-viewport");
  let svg = viewport.querySelector("svg");
  const fullGraph = svg.cloneNode(true);
  let initialView = svg.getAttribute("viewBox");
  let initialWidth = svg.viewBox.baseVal.width;
  function setView(x, y, width, height) {
    svg.setAttribute("viewBox", [x, y, width, height].join(" "));
  }
  function zoom(factor, focus) {
    const view = svg.viewBox.baseVal;
    const x = focus ? focus.x : view.x + view.width / 2;
    const y = focus ? focus.y : view.y + view.height / 2;
    const width = view.width * factor;
    if (width < initialWidth / 32 || width > initialWidth * 3) return;
    setView(x + (view.x - x) * factor, y + (view.y - y) * factor, width, view.height * factor);
  }
  section.querySelector("[data-zoom-in]").addEventListener("click", () => zoom(0.75));
  section.querySelector("[data-zoom-out]").addEventListener("click", () => zoom(1 / 0.75));
  section.querySelector("[data-zoom-reset]").addEventListener("click", () => svg.setAttribute("viewBox", initialView));
  section.querySelector("[data-graph-focus]").addEventListener("change", (event) => {
    const key = event.target.value;
    const source = key ? section.querySelector('template[data-focus="' + CSS.escape(key) + '"]').content.firstElementChild : fullGraph;
    svg = source.cloneNode(true);
    viewport.replaceChildren(svg);
    initialView = svg.getAttribute("viewBox");
    initialWidth = svg.viewBox.baseVal.width;
    svg.classList.add("graph-interactive");
  });
  viewport.addEventListener("wheel", (event) => {
    if (!event.ctrlKey && !event.metaKey) return;
    const matrix = svg.getScreenCTM();
    if (!matrix) return;
    event.preventDefault();
    const focus = new DOMPoint(event.clientX, event.clientY).matrixTransform(matrix.inverse());
    zoom(event.deltaY < 0 ? 0.85 : 1 / 0.85, focus);
  }, {passive:false});
  let pointer = null;
  let dragged = false;
  viewport.addEventListener("pointerdown", (event) => {
    if (event.button !== 0 || pointer) return;
    dragged = false;
    pointer = {id:event.pointerId, x:event.clientX, y:event.clientY};
  });
  viewport.addEventListener("pointermove", (event) => {
    if (!pointer || pointer.id !== event.pointerId) return;
    const dx = event.clientX - pointer.x;
    const dy = event.clientY - pointer.y;
    if (!dragged) {
      if (Math.hypot(dx, dy) < 4) return;
      dragged = true;
      viewport.setPointerCapture(pointer.id);
      svg.classList.add("graph-dragging");
    }
    const view = svg.viewBox.baseVal;
    const scale = Math.min(svg.clientWidth / view.width, svg.clientHeight / view.height);
    setView(view.x - dx / scale, view.y - dy / scale, view.width, view.height);
    pointer.x = event.clientX;
    pointer.y = event.clientY;
  });
  function endDrag(event) {
    if (!pointer || pointer.id !== event.pointerId) return;
    if (viewport.hasPointerCapture(pointer.id)) viewport.releasePointerCapture(pointer.id);
    svg.classList.remove("graph-dragging");
    pointer = null;
  }
  for (const name of ["pointerup","pointercancel","pointerleave","lostpointercapture"]) {
    viewport.addEventListener(name, endDrag);
  }
  viewport.addEventListener("click", (event) => {
    if (dragged && event.detail > 0) {
      event.preventDefault();
      event.stopPropagation();
    }
  }, true);
  svg.classList.add("graph-interactive");
  section.querySelector(".graph-controls").hidden = false;
})();
"""


def numbered(row):
    return "." in row["key"]


def entry_name(row):
    if row["key"].endswith(".case"):
        section = row["key"].partition(".")[0]
        title = row.get("section_title", row["title"]).removeprefix(f"Section {section}. ")
        return f'Section {section} conclusion — {title}'
    if numbered(row):
        return f'{row["kind"]} {row["key"]} — {row["title"]}'
    return row["title"]


def quote(value):
    return json.dumps(value, ensure_ascii=False)


def dot_graph(rows, edges, anchor, focus=None):
    lookup = {r["key"]: r for r in rows}
    direction = "TB" if focus is None else "LR"
    separation = 'ranksep="1.25", nodesep="0.13"' if focus is None else 'ranksep="0.8", nodesep="0.17"'
    dot = [
        "strict digraph dependencies {",
        f"graph [bgcolor=transparent, outputorder=edgesfirst, rankdir={direction}, "
        f'{separation}, splines=polyline, pad="0.16"];',
        'node [fontname="Times New Roman", fontsize=14, width=0.38, height=0.32, '
        'margin="0.08,0.035", penwidth=1.5];',
        'edge [arrowhead=vee, color="#555555", arrowsize=0.65, penwidth=0.75];',
    ]
    for row in rows:
        key = row["key"]
        shape = "ellipse" if numbered(row) else "box"
        text = key if numbered(row) else fill(row["title"], width=22, break_long_words=False, break_on_hyphens=False)
        if key.endswith(".case"):
            text = "§" + key.partition(".")[0] + " conclusion"
        state = result_status(row)
        status = STATUS_LABELS[state]
        if state in {"formalized", "hypothesis-stated"}:
            style = 'style=filled,color="#386b9b",fillcolor="#d7e8fa"'
        elif state == "verified":
            style = 'style=filled,color="#247357",fillcolor="#d4f1e5"'
        elif state == "conditional-proof":
            style = 'style=filled,color="#644791",fillcolor="#e9e3f6"'
        elif state == "statement-checked":
            style = 'style=filled,color="#a6751a",fillcolor="#fff4da"'
        elif state == "external-statement":
            style = 'style=filled,color="#356f79",fillcolor="#dceff1"'
        elif state == "external-statement-review":
            style = 'style=filled,color="#aa545c",fillcolor="#f8e6e7"'
        elif numbered(row):
            style = 'color="#c76a26"'
        else:
            style = 'style=filled,color="#607488",fillcolor="#e9edf2"'
        emphasis = ",penwidth=3" if key == focus else ""
        tip = f"{entry_name(row)} · {status}"
        dot.append(f'{quote(key)} [shape={shape},{style}{emphasis},label={quote(text)},'
                   f'URL={quote("#" + anchor(key))},tooltip={quote(tip)}];')
    for source, target in edges:
        tip = f'{entry_name(lookup[source])} → {entry_name(lookup[target])}'
        dot.append(f"{quote(source)} -> {quote(target)} [edgetooltip={quote(tip)}];")
    dot.append("}")
    return "\n".join(dot)


def render_dependency_graph(rows, anchor):
    """Return the bottom section. Each arrow runs from a prerequisite to a use."""
    index = {row["key"]: row for row in rows}
    if len(index) != len(rows):
        raise ValueError("Invalid or duplicate blueprint entry")
    edges = [(key, row["key"]) for row in rows if numbered(row) or row.get("principal_induction")
             for key in row["uses"]]
    if len(set(edges)) != len(edges) or any(u not in index or u == v for u, v in edges):
        raise ValueError("Duplicate, unknown, or circular direct dependency")
    neighbors = defaultdict(list)
    for u, v in edges:
        neighbors[u].append((u, v))
        neighbors[v].append((u, v))
    graphs = [dot_graph(rows, edges, anchor)]
    for key in index:
        incident = neighbors[key]
        names = {key} | {n for edge in incident for n in edge}
        local = [r for r in rows if r["key"] in names]
        graphs.append(dot_graph(local, incident, anchor, key))
    batch = subprocess.run(["dot", "-Tsvg"], input="\n".join(graphs), encoding="utf-8",
                           capture_output=True, check=True)
    svgs = re.findall(r"<svg\b.*?</svg>", batch.stdout, flags=re.DOTALL)
    if len(svgs) != len(graphs):
        raise ValueError("Graphviz did not render every dependency graph")
    for i, key in enumerate([None, *index]):
        name = "Dependencies of the proof" if key is None else "Dependencies and uses of " + entry_name(index[key])
        # XLink is produced by Graphviz. Supplying the SVG 2 attribute as
        # well makes the same links available to standard HTML link checks.
        svgs[i] = re.sub(r'xlink:href="([^"]+)"', r'href="\1" xlink:href="\1"', svgs[i])
        svgs[i] = svgs[i].replace("<svg ", f'<svg role="group" aria-label="{escape(name, quote=True)}" ', 1)
    templates = "\n".join(f'<template data-focus="{escape(key, quote=True)}">{svg}</template>'
                          for key, svg in zip(index, svgs[1:]))
    groups = []
    for is_numbered, heading in [(True, "Paper results"), (False, "Supporting results")]:
        options = "".join(f'<option value="{escape(r["key"], quote=True)}">{escape(entry_name(r))}</option>'
                          for r in rows if numbered(r) == is_numbered)
        groups.append(f'<optgroup label="{heading}">{options}</optgroup>')
    count = sum(numbered(row) for row in rows)
    return f'''<section id="dependency-graph"><h2>Blueprint dependency graph</h2>
<div class="graph-tools">
<p>The graph displays {len(edges)} dependencies among {count} paper entries and {len(rows)-count} supporting results, including the principal theorems of cohomological induction. Each arrow points from a prerequisite to the result that uses it. Select a node for its statement or open the <a href="#paper-section-foundations">supporting library</a>.</p>
<details><summary>Legend</summary><ul class="graph-legend">
<li><span class="graph-swatch" aria-hidden="true"></span> Paper result awaiting formalization</li>
<li><span class="graph-swatch graph-supporting" aria-hidden="true"></span> Supporting result awaiting formalization</li>
<li><span class="graph-swatch graph-definition" aria-hidden="true"></span> Definition or hypothesis stated in Lean</li>
<li><span class="graph-swatch graph-statement-checked" aria-hidden="true"></span> {STATUS_LABELS["statement-checked"]}</li>
<li><span class="graph-swatch graph-verified" aria-hidden="true"></span> Verified in Lean</li>
<li><span class="graph-swatch graph-conditional-proof" aria-hidden="true"></span> Conditional result checked in Lean</li>
<li><span class="graph-swatch graph-external-statement" aria-hidden="true"></span> External statement formalized</li>
<li><span class="graph-swatch graph-statement-review" aria-hidden="true"></span> External statement needs review</li>
</ul><p>Ellipses represent paper entries and rectangles represent supporting results. Hover over a number to see its full title. Choose an entry under “Focus” to display its
prerequisites and the entries that use it.</p></details>
<div class="graph-controls" hidden>
<button type="button" data-zoom-in>Zoom in</button>
<button type="button" data-zoom-out>Zoom out</button>
<button type="button" data-zoom-reset>Reset view</button><span>Drag to pan</span>
<label for="dependency-focus">Focus</label>
<select id="dependency-focus" data-graph-focus><option value="">Whole graph</option>{''.join(groups)}</select>
</div></div>
<div class="graph-viewport">{svgs[0]}</div>
{templates}
<script>{GRAPH_CONTROLS}</script>
</section>'''
