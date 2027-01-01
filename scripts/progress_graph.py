"""Render the numbered dependencies in the blueprint's Graphviz style."""

import json
import subprocess


GRAPH_CSS = """
#dependency-graph {border-top:1px solid var(--line); margin-top:20px}
.graph-tools {margin-bottom:10px; font:.85rem/1.6 Arial,Helvetica,sans-serif}
.graph-legend {display:flex; flex-wrap:wrap; gap:4px 16px; margin:0 0 8px; padding:0; list-style:none}
.graph-legend > li {display:inline-flex; align-items:center; gap:6px}
.graph-swatch {display:inline-block; width:15px; height:11px; border:1px solid #163525; border-radius:50%}
.graph-definition {border-radius:0; background:#b0eca3}
.graph-proved {background:#1cac78}
.graph-relative {background:#1cac78; border-color:#174e9e}
.graph-conditional {background:#e8f2fa; border-color:#174e9e; border-width:2px}
.graph-application {background:#e8f2fa; border-color:#336d84}
.graph-admitted {background:#d6e4ff; border-color:#174e9e}
.graph-supporting {border-radius:2px; background:#e9edf2; border-color:#607488}
.graph-controls button {font:inherit; background:white; color:var(--ink); border:1px solid #b8c0bd;
    border-radius:4px; padding:4px 10px; cursor:pointer}
.graph-controls button:hover {background:#eaf4ed}
.graph-viewport {
    --graph-width:min(1480px, calc(100vw - 64px));
    box-sizing:border-box; width:var(--graph-width); margin-inline:calc((100% - var(--graph-width)) / 2);
    aspect-ratio:1.7; min-height:360px; border:1px solid var(--line); background:white; overflow:hidden
}
.graph-viewport svg {display:block; width:100%; height:100%}
.graph-viewport svg.graph-interactive {cursor:grab; touch-action:none; user-select:none}
.graph-viewport svg.graph-dragging {cursor:grabbing}
.graph-viewport .node a:hover :is(ellipse,polygon),.graph-viewport .node a:focus :is(ellipse,polygon) {
    stroke:#151c19; stroke-width:2.5}
"""


GRAPH_CONTROLS = """
(() => {
  const section = document.getElementById("dependency-graph");
  const svg = section.querySelector("svg");
  const view = svg.viewBox.baseVal;
  const initialView = svg.getAttribute("viewBox");
  const initialWidth = view.width;
  function setView(x, y, width, height) {
    svg.setAttribute("viewBox", [x, y, width, height].join(" "));
  }
  function zoom(factor, focusX = view.x + view.width / 2, focusY = view.y + view.height / 2) {
    const width = view.width * factor;
    if (width < initialWidth / 16 || width > initialWidth * 3) return;
    setView(focusX + (view.x - focusX) * factor, focusY + (view.y - focusY) * factor,
            width, view.height * factor);
  }
  section.querySelector("[data-zoom-in]").addEventListener("click", () => zoom(0.75));
  section.querySelector("[data-zoom-out]").addEventListener("click", () => zoom(1 / 0.75));
  section.querySelector("[data-zoom-reset]").addEventListener("click", () => {
    svg.setAttribute("viewBox", initialView);
  });
  svg.addEventListener("wheel", (event) => {
    if (!event.ctrlKey && !event.metaKey) return;
    event.preventDefault();
    const transform = svg.getScreenCTM();
    if (!transform) return;
    const point = new DOMPoint(event.clientX, event.clientY).matrixTransform(transform.inverse());
    zoom(event.deltaY < 0 ? 0.85 : 1 / 0.85, point.x, point.y);
  }, {passive: false});

  svg.querySelectorAll("a").forEach(link => link.addEventListener("click", event => {
    const id = (link.getAttribute("href") || link.getAttribute("xlink:href") || "").slice(1);
    const item = document.getElementById(id);
    if (!item || dragged) return;
    event.preventDefault();
    item.closest("details.paper-section").open = true;
    item.scrollIntoView({block:"center"});
    history.replaceState(null, "", "#" + id);
  }));
  let pointer = null;
  let dragged = false;
  svg.addEventListener("pointerdown", (event) => {
    if (event.button !== 0 || pointer) return;
    dragged = false;
    pointer = {id: event.pointerId, x: event.clientX, y: event.clientY};
  });
  svg.addEventListener("pointermove", (event) => {
    if (!pointer || pointer.id !== event.pointerId) return;
    const dx = event.clientX - pointer.x;
    const dy = event.clientY - pointer.y;
    if (!dragged) {
      if (Math.hypot(dx, dy) < 4) return;
      dragged = true;
      svg.setPointerCapture(event.pointerId);
      svg.classList.add("graph-dragging");
    }
    const scale = Math.min(svg.clientWidth / view.width, svg.clientHeight / view.height);
    setView(view.x - dx / scale, view.y - dy / scale, view.width, view.height);
    pointer.x = event.clientX;
    pointer.y = event.clientY;
  });
  for (const name of ["pointerup", "pointercancel", "lostpointercapture", "pointerleave"]) {
    svg.addEventListener(name, (event) => {
      if (!pointer || pointer.id !== event.pointerId) return;
      pointer = null;
      svg.classList.remove("graph-dragging");
    });
  }
  svg.addEventListener("click", (event) => {
    if (dragged && event.detail > 0) {
      event.preventDefault();
      event.stopPropagation();
    }
  }, true);
  svg.classList.add("graph-interactive");
  section.querySelector(".graph-controls").hidden = false;
})();
"""


def result_anchor(number: str) -> str:
    return "paper-result-" + number.replace(".", "-")


def render_dependency_graph(paper: list[dict], labels: dict[str, str],
                            audit: dict | None, source_link) -> str:
    """Embed a single directed graph, with an offline view and optional controls."""
    if not paper or audit is None:
        return ""
    nodes = {item["number"]: item for item in paper}
    supporting = {}
    if set(nodes) & set(supporting) or set(audit["witnesses"]) != set(nodes) | set(supporting):
        raise ValueError("The Lean dependency report does not cover the numbered paper results.")
    styles = {
        "formalized": 'style=filled, color="#248524", fillcolor="#b0eca3"',
        "proved": 'style=filled, color="#248524", fillcolor="#1cac78"',
        "proved-with-admissions": 'style=filled, color="#174e9e", fillcolor="#1cac78"',
        "proved-conditionally": 'style=filled, color="#174e9e", penwidth=2, fillcolor="#e8f2fa"',
        "proved-application": 'style=filled, color="#336d84", fillcolor="#e8f2fa"',
        "paper-input": 'style=filled, color="#174e9e", fillcolor="#d6e4ff"',
        "conjecture": 'style=dashed',
    }
    def quote(value: str) -> str:
        return json.dumps(value, ensure_ascii=False)

    def short(name: str) -> str:
        return name.removeprefix("ClassicalFPP.")

    def label(number: str) -> str:
        return nodes[number]["name"] if number in nodes else supporting[number]["label"]

    dot = [
        'strict digraph dependencies {',
        'graph [bgcolor=transparent, outputorder=edgesfirst, rankdir=TB, '
        'nodesep=0.04, ranksep="1.6 equally", splines=polyline, pad=0.14];',
        'node [fontname="Times New Roman", fontsize=14, width=0.38, height=0.32, '
        'margin="0.08,0.035", penwidth=1.5];',
        'edge [arrowhead=vee, color="#555555", arrowsize=0.65, penwidth=0.75];',
    ]
    for item in paper:
        number = item["number"]
        tooltip = f'{item["name"]} — {item["title"]}. {labels[item["status"]]}'
        declarations = audit["witnesses"][number]
        if declarations:
            tooltip += " · " + ", ".join(map(short, declarations))
        shape = "box" if item["name"].startswith(("Definition ", "Hypothesis ")) else "ellipse"
        style = styles.get(item["status"], 'color="#c76a26"')
        dot.append(
            f'{quote(number)} [label={quote(number)}, shape={shape}, {style}, '
            f'URL={quote("#" + result_anchor(number))}, tooltip={quote(tooltip)}];')
    for edge in ({"from": dep if isinstance(dep, str) else dep["number"], "to": item["number"]}
                 for item in paper for dep in item["dependencies"]):
        source, target = edge["from"], edge["to"]
        tooltip = [f'{label(source)} → {label(target)}']
        style = "solid"
        weight = ""
        dot.append(f'{quote(source)} -> {quote(target)} [style={style}, '
                   f'edgetooltip={quote(" | ".join(tooltip))}{weight}];')
    dot.append("}")
    try:
        raw_svg = subprocess.run(
            ["dot", "-Tsvg"], input="\n".join(dot), encoding="utf-8",
            capture_output=True, check=True).stdout
    except FileNotFoundError as error:
        raise RuntimeError("Graphviz dot is required to regenerate the offline graph.") from error
    svg = raw_svg[raw_svg.index("<svg"):].replace(
        "<svg ", '<svg role="group" aria-label="Numbered result dependencies" ', 1)
    scope = audit["scope"]
    report_url = source_link("docs/knowledge/paper/lean-dependencies.json")
    return f'''<section id="dependency-graph"><h2>Dependency graph</h2>
<div class="graph-tools">
<p>The arrows give the mathematical prerequisites of all {scope["numbered_results"]} numbered entries.
The <a href="{report_url}">formal sources</a> identify the cited declarations and, separately,
the paths in the verified proof of Theorem 2.3.</p>
<details><summary>Legend</summary>
<ul class="graph-legend">
<li><span class="graph-swatch graph-definition" aria-hidden="true"></span> Formalized definition</li>
<li><span class="graph-swatch graph-proved" aria-hidden="true"></span> Proved in Lean</li>
<li><span class="graph-swatch graph-relative" aria-hidden="true"></span> Proved using external results</li>
<li><span class="graph-swatch graph-conditional" aria-hidden="true"></span> Proved under the three §7 hypotheses</li>
<li><span class="graph-swatch graph-application" aria-hidden="true"></span> Proved for the stated application</li>
<li><span class="graph-swatch graph-admitted" aria-hidden="true"></span> Cited theorem</li>
<li><span class="graph-swatch" aria-hidden="true"></span> Unfinished result or conjecture</li>
</ul>
<p>Definitions and hypotheses appear in boxes. Other numbered entries appear in ellipses.
Arrows run from prerequisites to their applications. Select a number to open its entry.</p>
</details>
<div class="graph-controls" hidden>
<button type="button" data-zoom-in>Zoom in</button>
<button type="button" data-zoom-out>Zoom out</button>
<button type="button" data-zoom-reset>Reset view</button>
<span>Drag to pan</span></div>
</div>
<div class="graph-viewport">{svg}</div>
<script>{GRAPH_CONTROLS}</script>
</section>'''
