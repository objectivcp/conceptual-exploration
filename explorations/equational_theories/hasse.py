"""Hasse diagram page of the varieties a set of laws defines, from the JSON
`monoid.py report` writes (varieties.json).

    python -m explorations.equational_theories.hasse results/monoid5/varieties.json -o page.html

The varieties are drawn in layers, larger ones above, each joined to its
maximal subvarieties:

1. ranks: each variety as low as its subvarieties allow, then moved within
   the range its neighbours allow while that shortens the edges or evens out
   the layers;
2. an edge spanning several layers passes through a point on each;
3. the order within the layers: barycentre sweeps and swaps of neighbours,
   from seeded random starts, the fewest crossings kept;
4. horizontal positions: packed, then pulled towards the neighbours'
   positions, each layer fitted in its order by pooling adjacent blocks.

The SVG is static. The page's script (hasse_template.html) selects a
variety and shows the laws defining it, monoids generating it and its
neighbours, and lists the classes and monoids.
"""

from __future__ import annotations

import argparse
import collections
import html
import json
import random
from collections.abc import Sequence
from pathlib import Path

TEMPLATE = Path(__file__).parent / "hasse_template.html"
FAMILY_CLASS = {"group": "group", "band": "band", "completely regular": "cr", "aperiodic": "aper",
                "periodic": "per", "not periodic": "nper", "trivial": "triv"}
# Text metrics of the drawing, in pixels.
CHAR, LINE, PAD_X, PAD_TOP, ID_HEIGHT = 7.3, 16, 12, 6, 13
GAP, POINT_GAP, LAYER_GAP, MARGIN = 16, 10, 58, 20


def ranks(ids: Sequence[str], down: dict, up: dict) -> dict[str, int]:
    """The layer of each variety, 0 at the top; `ids` lists larger
    varieties before their subvarieties."""
    height: dict[str, int] = {}
    for v in reversed(ids):
        height[v] = max((height[c] + 1 for c in down[v]), default=0)
    top = max(height.values())
    rank = {v: top - height[v] for v in ids}
    rank[ids[0]] = 0

    def cost(r: dict) -> float:
        span = sum(r[b] - r[a] for a in ids for b in down[a])
        return span + 0.35 * sum(w * w for w in collections.Counter(r.values()).values())

    best = cost(rank)
    for _ in range(30):
        improved = False
        for v in ids:
            if not up[v] or not down[v]:
                continue
            for r in range(max(rank[p] for p in up[v]) + 1, min(rank[c] for c in down[v])):
                old, rank[v] = rank[v], r
                if (c := cost(rank)) < best - 1e-9:
                    best, improved = c, True
                else:
                    rank[v] = old
        if not improved:
            break
    return rank


class Layout:
    """Layers, the order within them and the coordinates of the varieties and
    of the points long edges pass through."""

    def __init__(self, varieties: Sequence[dict], laws_shown: dict[str, list[str]], restarts: int = 60):
        ids = [v["id"] for v in varieties]
        self.down = {v["id"]: v["covers"] for v in varieties}
        up = collections.defaultdict(list)
        for a in ids:
            for b in self.down[a]:
                up[b].append(a)
        rank = ranks(ids, self.down, up)
        self.layers: list[list[str]] = [[] for _ in range(max(rank.values()) + 1)]
        for v in ids:
            self.layers[rank[v]].append(v)
        self.rank = dict(rank)
        self.real = set(ids)
        self.chains: dict[tuple[str, str], list[str]] = {}
        for a in ids:
            for b in self.down[a]:
                path = [a]
                for r in range(rank[a] + 1, rank[b]):
                    point = f"_{a}_{b}_{r}"
                    self.rank[point] = r
                    self.layers[r].append(point)
                    path.append(point)
                self.chains[(a, b)] = path + [b]
        self.below = collections.defaultdict(list)
        self.above = collections.defaultdict(list)
        for path in self.chains.values():
            for p, q in zip(path, path[1:]):
                self.below[p].append(q)
                self.above[q].append(p)
        self.size = {}
        for n in self.rank:
            if n in self.real:
                lines = laws_shown[n]
                self.size[n] = (max(64, max(map(len, lines)) * CHAR + 2 * PAD_X),
                                PAD_TOP + ID_HEIGHT + LINE * len(lines) + 7)
            else:
                self.size[n] = (0, 0)
        self._order(restarts)
        self._positions()

    def crossings(self, layers: list[list[str]]) -> int:
        total = 0
        for r in range(len(layers) - 1):
            pos = {n: i for i, n in enumerate(layers[r + 1])}
            edges = [(i, pos[q]) for i, p in enumerate(layers[r]) for q in self.below[p]]
            total += sum((a1 - a2) * (b1 - b2) < 0
                         for k, (a1, b1) in enumerate(edges) for a2, b2 in edges[k + 1:])
        return total

    def _sweep(self, layers: list[list[str]], downward: bool) -> None:
        for r in (range(1, len(layers)) if downward else range(len(layers) - 2, -1, -1)):
            pos = {n: i for i, n in enumerate(layers[r - 1] if downward else layers[r + 1])}
            neighbours = self.above if downward else self.below

            def key(n: str, i: int) -> float:
                ps = [pos[m] for m in neighbours[n] if m in pos]
                return sum(ps) / len(ps) if ps else i

            layers[r] = [n for _, n in sorted(((key(n, i), n) for i, n in enumerate(layers[r])), key=lambda t: t[0])]

    def _transpose(self, layers: list[list[str]]) -> None:
        changed = True
        while changed:
            changed = False
            for layer in layers:
                for i in range(len(layer) - 1):
                    before = self.crossings(layers)
                    layer[i], layer[i + 1] = layer[i + 1], layer[i]
                    if self.crossings(layers) < before:
                        changed = True
                    else:
                        layer[i], layer[i + 1] = layer[i + 1], layer[i]

    def _order(self, restarts: int) -> None:
        rng = random.Random(5)
        initial = [list(layer) for layer in self.layers]
        best, fewest = None, None
        for restart in range(restarts):
            layers = [list(layer) for layer in initial]
            if restart:
                for layer in layers:
                    rng.shuffle(layer)
            for it in range(16):
                self._sweep(layers, it % 2 == 0)
            self._transpose(layers)
            count = self.crossings(layers)
            if fewest is None or count < fewest:
                best, fewest = [list(layer) for layer in layers], count
        self.layers, self.fewest = best, fewest

    def _separation(self, a: str, b: str) -> float:
        gap = GAP if a in self.real and b in self.real else POINT_GAP
        return self.size[a][0] / 2 + gap + self.size[b][0] / 2

    def _fit(self, layer: list[str], want: dict, weight: dict) -> None:
        """Positions for the layer in its order, as close to `want` as the
        separations allow: a weighted isotonic fit, pooling adjacent blocks."""
        offsets = [0.0]
        for i in range(1, len(layer)):
            offsets.append(offsets[-1] + self._separation(layer[i - 1], layer[i]))
        blocks: list[list] = []
        for i, n in enumerate(layer):
            blocks.append([weight[n], weight[n] * (want[n] - offsets[i]), i, i])
            while len(blocks) > 1 and blocks[-2][1] / blocks[-2][0] > blocks[-1][1] / blocks[-1][0]:
                last = blocks.pop()
                blocks[-1][0] += last[0]
                blocks[-1][1] += last[1]
                blocks[-1][3] = last[3]
        for total, weighted, i0, i1 in blocks:
            for i in range(i0, i1 + 1):
                self.x[layer[i]] = weighted / total + offsets[i]

    def _positions(self) -> None:
        self.x: dict[str, float] = {}
        for layer in self.layers:
            cur = 0.0
            for i, n in enumerate(layer):
                cur += self._separation(layer[i - 1], n) if i else 0
                self.x[n] = cur
            for n in layer:
                self.x[n] -= cur / 2
        for it in range(60):
            for r in (range(1, len(self.layers)) if it % 2 == 0 else range(len(self.layers) - 2, -1, -1)):
                want, weight = {}, {}
                for n in self.layers[r]:
                    both = self.above[n] + self.below[n]
                    ns = both if it > 40 else (self.above[n] if it % 2 == 0 else self.below[n])
                    ns = ns or both
                    ws = [1.0 if n in self.real and m in self.real else 4.0 for m in ns]
                    want[n] = sum(self.x[m] * w for m, w in zip(ns, ws)) / sum(ws) if ns else self.x[n]
                    weight[n] = 1.0 if n in self.real else 3.0
                self._fit(self.layers[r], want, weight)
        left = min(self.x[n] - self.size[n][0] / 2 for n in self.x)
        right = max(self.x[n] + self.size[n][0] / 2 for n in self.x)
        for n in self.x:
            self.x[n] += MARGIN - left
        self.width = right - left + 2 * MARGIN
        heights = [max([self.size[n][1] for n in layer if n in self.real], default=20) for layer in self.layers]
        self.layer_top, cur = [], MARGIN
        for h in heights:
            self.layer_top.append(cur)
            cur += h + LAYER_GAP
        self.layer_height = heights
        self.height = cur - LAYER_GAP + MARGIN

    def middle(self, n: str) -> float:
        r = self.rank[n]
        return self.layer_top[r] + self.layer_height[r] / 2

    def top(self, n: str) -> float:
        return self.middle(n) - self.size[n][1] / 2

    def bottom(self, n: str) -> float:
        return self.middle(n) + self.size[n][1] / 2


def laws_shown(data: dict) -> dict[str, list[str]]:
    """The lines of each variety's box: its laws, "all monoids" for the
    largest, and the trivial law for the smallest."""
    varieties = data["varieties"]
    shown = {v["id"]: v["laws"] or ["all monoids"] for v in varieties}
    trivial = varieties[-1]
    shown[trivial["id"]] = trivial["laws"] or ["1 = x"]
    return shown


def svg(data: dict, layout: Layout, shown: dict[str, list[str]]) -> str:
    parts = []
    for (a, b), path in layout.chains.items():
        points = [(layout.x[a], layout.bottom(a))] + [(layout.x[n], layout.middle(n)) for n in path[1:-1]]
        points.append((layout.x[b], layout.top(b)))
        d = f"M{points[0][0]:.1f},{points[0][1]:.1f}"
        for (x0, y0), (x1, y1) in zip(points, points[1:]):
            my = (y0 + y1) / 2
            d += f" C{x0:.1f},{my:.1f} {x1:.1f},{my:.1f} {x1:.1f},{y1:.1f}"
        parts.append(f'<path class="edge" data-a="{a}" data-b="{b}" d="{d}"/>')
    for v in data["varieties"]:
        n = v["id"]
        w, h = layout.size[n]
        x0, y0 = layout.x[n] - w / 2, layout.top(n)
        lines = shown[n]
        g = [f'<g class="node f-{FAMILY_CLASS[v["family"]]}" data-id="{n}" tabindex="0" role="button" '
             f'aria-label="{html.escape(n + ": " + "; ".join(lines))}">',
             f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{w:.1f}" height="{h:.1f}" rx="7"/>',
             f'<text class="vid" x="{x0 + 8:.1f}" y="{y0 + PAD_TOP + 9:.1f}">{n}</text>']
        if v["commutative"]:
            g.append(f'<text class="comm" x="{x0 + w - 8:.1f}" y="{y0 + PAD_TOP + 9:.1f}" '
                     f'text-anchor="end">ab=ba</text>')
        for i, line in enumerate(lines):
            g.append(f'<text class="{"law" if v["laws"] else "law all"}" x="{layout.x[n]:.1f}" '
                     f'y="{y0 + PAD_TOP + ID_HEIGHT + LINE * i + 12:.1f}" text-anchor="middle">'
                     f'{html.escape(line)}</text>')
        parts.append("".join(g) + "</g>")
    return (f'<svg id="hasse" viewBox="0 0 {layout.width:.0f} {layout.height:.0f}" width="{layout.width:.0f}" '
            f'height="{layout.height:.0f}" role="img" aria-label="Hasse diagram of the {len(data["varieties"])} '
            f'varieties of monoids defined by laws of order at most {data["max_order"]}, larger varieties above, '
            f'each joined to its maximal subvarieties below.">' + "".join(parts) + "</svg>")


def page(data: dict, title: str | None = None, note: str = "", footer: str = "", restarts: int = 60,
         standalone: bool = False) -> str:
    """The page: the template with the counts, the diagram and the data. The
    template is a page's content, for a host that wraps it in a document;
    with `standalone`, a whole HTML document to open in a browser."""
    shown = laws_shown(data)
    layout = Layout(data["varieties"], shown, restarts)
    trivial = next(c for c in data["classes"] if c["defines"] == data["varieties"][-1]["id"])
    n = data["max_order"]
    fields = {
        "TITLE": html.escape(title or f"ETMon({n}) Lattice"),
        "ORDER": str(n),
        "LAWS": f"{data['laws']:,}",
        "CLASSES": str(len(data["classes"])),
        "VARIETIES": str(len(data["varieties"])),
        "COVERS": str(sum(len(v["covers"]) for v in data["varieties"])),
        "TRIVIAL_LAWS": f"{trivial['laws']:,}",
        "NOTE": html.escape(note),
        "FOOTER": html.escape(footer or f"From {data['results']}."),
    }
    text = TEMPLATE.read_text()
    for key, value in fields.items():
        text = text.replace("{{" + key + "}}", value)
    text = text.replace("/*DATA*/null", json.dumps(data, ensure_ascii=False)).replace(
        "<!--SVG-->", svg(data, layout, shown))
    if standalone:
        head, body = text.split("</style>", 1)
        text = ('<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
                '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
                f'{head}body {{ margin: 0; }}\n</style>\n</head>\n<body>\n{body}\n</body>\n</html>\n')
    return text


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("varieties", type=Path, help="The varieties.json of monoid.py report.")
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--title", help="The page's name (default: ETMon(n) Lattice).")
    parser.add_argument("--note", default="", help="A sentence after the opening counts.")
    parser.add_argument("--footer", default="", help="How the result was found (default: its directory).")
    parser.add_argument("--restarts", type=int, default=60, help="Random starts for the order within layers.")
    parser.add_argument("--standalone", action="store_true",
                        help="Write a whole HTML document, to open in a browser, not a page for a host to wrap.")
    args = parser.parse_args(argv)
    args.output.write_text(page(json.loads(args.varieties.read_text()), args.title, args.note, args.footer,
                                args.restarts, args.standalone))


if __name__ == "__main__":
    main()
