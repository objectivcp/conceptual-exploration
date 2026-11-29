"""Unit tests for magmas described by a construction instead of a table."""

import json

import pytest

from explorations.equational_theories.constructions import build, compact, entry, heisenberg_group, jordan_group
from explorations.equational_theories.magma import ETP, Equation


def test_the_jordan_group_has_exponent_p_and_is_not_2_engel():
    group = jordan_group(5)
    assert group.size == 625 and group.identity() == 0
    assert group.holds(Equation.parse("x = x * (x * (x * (x * (x * x))))"))
    # x y^2 x = y x^2 y fails: xy and yx do not commute.
    assert not group.holds(Equation.parse("x * (y * (y * x)) = y * (x * (x * y))"))


def test_a_construction_round_trips_through_a_file(tmp_path):
    group = heisenberg_group(3)
    dual = group.dual()
    assert dual.construction == {"kind": "heisenberg", "p": 3, "dual": True}
    path = tmp_path / "magmas.json"
    path.write_text(json.dumps([entry(group, name="H"), entry(dual, name="H^op")]))
    assert "table" not in path.read_text()
    loaded = ETP.load_magmas(path)
    assert [m.table for m in loaded] == [group.table, dual.table]
    assert [m.name for m in loaded] == ["H", "H^op"]


def test_compact_replaces_only_checked_tables():
    group = heisenberg_group(3)
    table = [list(r) for r in group.table]
    small = {"name": "M1", "size": 2, "table": [[0, 1], [1, 0]]}
    found = compact([small, {"name": "M2", "found_as": group.name, "size": 27, "table": table, "dual_of": None}])
    assert found[0] == small and found[1]["construction"] == {"kind": "heisenberg", "p": 3}
    assert build(found[1]["construction"]).table == group.table
    wrong = [r[:] for r in table]
    wrong[1][1] = wrong[1][2]
    with pytest.raises(ValueError):
        compact([{"name": "M2", "found_as": group.name, "size": 27, "table": wrong}])


def test_verify_computes_the_rows_of_constructed_groups_exactly():
    import random
    from explorations.equational_theories.certificates import parse_law, word_law
    from explorations.equational_theories.verify import constructed_holds, holds
    laws = ["xy = yx", "x = yyyx", "x = yyyyyx", "xyyx = yxxy", "xyxz = yxzx", "xxyy = yyxx", "x = xyxyxy"]
    small = heisenberg_group(3)
    for text in laws:
        law = word_law(text)
        assert constructed_holds({"kind": "heisenberg", "p": 3}, law) == holds([list(r) for r in small.table], law)
    # On the Jordan group of 625 elements, a failure found by sampling is
    # one the exact computation finds, and laws it says hold hold on samples.
    group = jordan_group(5)
    rnd = random.Random(0)
    for text in laws:
        law = word_law(text)
        exact = constructed_holds({"kind": "jordan", "p": 5}, law)
        variables = sorted(set(text) - {" ", "="})
        for _ in range(300):
            values = {v: rnd.randrange(group.size) for v in variables}
            def value(word):
                result = values[word[0]]
                for c in word[1:]:
                    result = group.table[result][values[c]]
                return result
            u, v = (side.strip() for side in text.split("="))
            if value(u) != value(v):
                assert not exact
                break
        else:
            assert exact
