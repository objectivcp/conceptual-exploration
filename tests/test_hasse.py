"""Unit tests for the Hasse diagram page of a lattice of varieties."""

import xml.dom.minidom

from explorations.equational_theories.hasse import Layout, laws_shown, page


def variety(id, laws, covers, family, classes):
    return {"id": id, "laws": laws, "classes": classes, "covers": covers, "dual": id, "family": family,
            "commutative": False, "generators": []}


# All monoids above bands and groups of exponent 2, both above the trivial variety.
DIAMOND = {
    "max_order": 1, "laws": 5, "results": "results/test",
    "classes": [
        {"id": "C1", "law": "x = x", "order": 0, "laws": 1, "others": [], "dual": "C1", "defines": "V1"},
        {"id": "C2", "law": "1 = x", "order": 0, "laws": 2, "others": ["x = y"], "dual": "C2", "defines": "V4"},
        {"id": "C3", "law": "x = x²", "order": 1, "laws": 1, "others": [], "dual": "C3", "defines": "V2"},
        {"id": "C4", "law": "1 = x²", "order": 1, "laws": 1, "others": [], "dual": "C4", "defines": "V3"},
    ],
    "varieties": [
        variety("V1", [], ["V2", "V3"], "not periodic", ["C1"]),
        variety("V2", ["x = x²"], ["V4"], "band", ["C1", "C3"]),
        variety("V3", ["1 = x²"], ["V4"], "group", ["C1", "C4"]),
        variety("V4", ["1 = x"], [], "trivial", ["C1", "C2", "C3", "C4"]),
    ],
    "monoids": [],
}


def test_a_diamond_is_drawn_in_three_layers_without_crossings():
    layout = Layout(DIAMOND["varieties"], laws_shown(DIAMOND), restarts=3)
    assert [sorted(layer) for layer in layout.layers] == [["V1"], ["V2", "V3"], ["V4"]]
    assert layout.fewest == 0
    assert layout.x["V2"] + layout.size["V2"][0] / 2 < layout.x["V3"] - layout.size["V3"][0] / 2 or \
        layout.x["V3"] + layout.size["V3"][0] / 2 < layout.x["V2"] - layout.size["V2"][0] / 2


def test_the_page_has_every_variety_and_cover():
    text = page(DIAMOND, restarts=3)
    drawing = text[text.index('<svg id="hasse"'):text.index("</svg>") + 6]
    xml.dom.minidom.parseString(drawing)
    assert drawing.count('class="node') == 4 and drawing.count('class="edge"') == 4
    assert "{{" not in text and "/*DATA*/null" not in text
    assert "<title>ETMon(1) Lattice</title>" in text and "all monoids" in drawing


def test_long_edges_pass_through_a_point_on_each_layer():
    # V1 > V2 > V3 > V5 and V1 > V4 > V5: the cover V1 > V4 spans two layers.
    varieties = [
        variety("V1", [], ["V2", "V4"], "not periodic", ["C1"]),
        variety("V2", ["a"], ["V3"], "periodic", []),
        variety("V3", ["b"], ["V5"], "periodic", []),
        variety("V4", ["c"], ["V5"], "periodic", []),
        variety("V5", ["1 = x"], [], "trivial", []),
    ]
    data = {"varieties": varieties}
    layout = Layout(varieties, laws_shown(data), restarts=2)
    assert len(layout.layers) == 4 and layout.rank["V4"] == 2
    assert len(layout.chains[("V1", "V4")]) == 3 and len(layout.chains[("V1", "V2")]) == 2


def test_a_standalone_page_is_a_whole_document():
    text = page(DIAMOND, restarts=2, standalone=True)
    assert text.startswith("<!doctype html>") and text.rstrip().endswith("</html>")
    head, body = text.split("<body>")
    assert "<title>" in head and "</style>" in head and '<svg id="hasse"' in body
