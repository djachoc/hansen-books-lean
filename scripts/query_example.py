"""Draw the part of the knowledge graph that answers the README example.

    uv run --with networkx --with matplotlib scripts/query_example.py

Each record below is looked up in graph/graphify-out/graph.json by its label, and every edge
drawn is read from the graph (the script stops if one is missing). The captions are short
summaries of the statements. The picture is written to assets/query_example.png.
"""
import argparse
import json
import pathlib

import matplotlib.pyplot as plt
import networkx as nx

# label prefix in the graph: (position, caption)
RECORDS = {
    "[ECON] Result (25.5 global": ((0.0, 1.5), r"probit: $H(x)=\lambda(x)(x+\lambda(x))>0$"),
    "[ECON] Result (27.5 Olsen": ((0.0, -1.5), r"Tobit: concave because $\lambda'(u)<0$"),
    "[PSE] Theorem 5.8 ": ((4.9, 1.5), r"$\mathrm{var}[U\,|\,U<x]=1-x\lambda(x)-\lambda(x)^2$"),
    "[PSE] Theorem 5.7 ": ((4.9, -1.5), r"$\lambda'(x)=-H(x)$ and $-1<\lambda'(x)<0$"),
    "[ECON] Result (27.10 selected": ((9.8, 2.35), r"Heckman: error variance $\sigma^2-\sigma_{21}^2H(Z'\gamma)$"),
    "[ECON] Result (27.4 Greene": ((9.8, 0.65), r"censored OLS: $\beta_{\mathrm{BLP}}=\beta(1-\pi)$"),
}
EDGES = [("[ECON] Result (25.5 global", "[PSE] Theorem 5.8 "), ("[ECON] Result (27.10 selected", "[PSE] Theorem 5.8 "),
         ("[ECON] Result (27.4 Greene", "[PSE] Theorem 5.8 "), ("[PSE] Theorem 5.7 ", "[PSE] Theorem 5.8 "),
         ("[ECON] Result (27.5 Olsen", "[PSE] Theorem 5.7 "), ("[ECON] Result (27.5 Olsen", "[ECON] Result (25.5 global")]
HUB = "[PSE] Theorem 5.8 "
TITLE = "One truncated normal variance behind probit, Heckman and censored regression"
COLOUR = {"PSE": "#20aa90", "ECON": "#448d9e"}
STAGE, INK, EDGE = "#0b1524", "#eef2f8", "#8a9ab3"


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--graph", default=root / "graph" / "graphify-out" / "graph.json")
    ap.add_argument("--out", default=root / "assets" / "query_example.png")
    a = ap.parse_args()

    g = json.loads(pathlib.Path(a.graph).read_text(encoding="utf-8"))
    G = nx.DiGraph()
    G.add_edges_from((e["source"], e["target"], {"relation": e["relation"]}) for e in g["links"])
    node = {p: next(n["id"] for n in g["nodes"] if n["label"].startswith(p)) for p in RECORDS}
    label = {n["id"]: n["label"] for n in g["nodes"]}

    fig, ax = plt.subplots(figsize=(13, 7.6), dpi=160)
    fig.patch.set_facecolor(STAGE)
    ax.set_facecolor(STAGE)
    box = {}
    for p, (xy, cap) in RECORDS.items():
        book, rest = label[node[p]][1:].split("] ", 1)
        head = rest.split(" (")[0]
        if " " not in head:  # "Result (25.5 global concavity ...)" has its number inside the brackets
            head += " " + rest.split(" (")[1].split(" ")[0]
        box[p] = ax.text(*xy, f"{book} {head}\n{cap}", ha="center", va="center", fontsize=10, color=INK,
                         linespacing=1.5, zorder=4,
                         bbox={"boxstyle": "round,pad=0.65", "facecolor": COLOUR[book],
                               "edgecolor": "#ffffff" if p == HUB else COLOUR[book],
                               "linewidth": 2.4 if p == HUB else 1})
    ax.set_xlim(-2.4, 12.6)
    ax.set_ylim(-2.3, 3.4)
    fig.canvas.draw()
    for p, q in EDGES:
        u, v = node[p], node[q]
        if not (G.has_edge(u, v) or G.has_edge(v, u)):
            raise SystemExit(f"no edge between {label[u]} and {label[v]}")
        s, t = (p, q) if G.has_edge(u, v) else (q, p)
        ax.annotate("", xy=RECORDS[t][0], xytext=RECORDS[s][0], zorder=5,
                    arrowprops={"arrowstyle": "-|>", "color": EDGE, "lw": 1.6, "mutation_scale": 18,
                                "patchA": box[s].get_bbox_patch(), "patchB": box[t].get_bbox_patch(),
                                "shrinkA": 3, "shrinkB": 3})
        (x0, y0), (x1, y1) = RECORDS[s][0], RECORDS[t][0]
        ax.text((x0 + x1) / 2, (y0 + y1) / 2, G.edges[node[s], node[t]]["relation"].replace("_", " "),
                ha="center", va="center", fontsize=8.5, color=EDGE, style="italic", zorder=6,
                bbox={"facecolor": STAGE, "edgecolor": "none", "pad": 1.5})
    ax.text(5.1, 3.2, TITLE, ha="center", fontsize=15,
            color=INK, weight="bold")
    for i, (book, name) in enumerate([("PSE", "Probability and Statistics for Economists"),
                                      ("ECON", "Econometrics")]):
        ax.text(8.0, -1.3 - 0.3 * i, "\u25a0 " + name, color=COLOUR[book], fontsize=10.5)
    ax.axis("off")
    pathlib.Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(a.out, facecolor=STAGE, bbox_inches="tight", pad_inches=0.25, metadata={"Software": None})
    print(f"wrote {a.out}: {len(RECORDS)} records, {len(EDGES)} edges, all read from the graph")


if __name__ == "__main__":
    main()
