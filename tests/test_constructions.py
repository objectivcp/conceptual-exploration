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
