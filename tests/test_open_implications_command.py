"""Unit tests for the command listing what an exploration of laws leaves open."""

import json
import re

import pytest

from conceptual_exploration.verification import check_open_closure_systems
from explorations.equational_theories.open_implications import main, read_results
from explorations.equational_theories.verify import read_open

LAWS = [
    {"id": 3, "equation": "x = (x * x)"},
    {"id": 4, "equation": "x = (x * y)"},
    {"id": 5, "equation": "x = (y * x)"},
    {"id": 43, "equation": "(x * y) = (y * x)"},
]
CONSTANT, LEFT_ZERO, SEMILATTICE = [[0, 0], [0, 0]], [[0, 0], [1, 1]], [[0, 0], [0, 1]]


@pytest.fixture
def results(tmp_path):
    """An exploration that knows that E4 and E5 imply E3, and one magma."""
    directory = tmp_path / "results"
    directory.mkdir()
    (tmp_path / "laws.json").write_text(json.dumps(LAWS))
    (directory / "settings.toml").write_text(f'equations = "{tmp_path / "laws.json"}"\nundecided = "reject"\naxiom = []\n')
    (directory / "implications.json").write_text(json.dumps([
        {"premise": [4], "conclusion": [3], "source": "confirmed"},
        {"premise": [5], "conclusion": [3], "source": "mapped"},
        {"premise": [4, 5], "conclusion": [43], "source": "tentatively rejected"},
        {"premise": [4, 43], "conclusion": [5], "source": "unconfirmed"},
    ]))
    (directory / "partial_context.cxt").write_text("B\n\n1\n4\n\nM1\nEq3\nEq4\nEq5\nEq43\n...X\n")
    return directory


def magmas(path, *tables):
    path.write_text(json.dumps([{"name": f"N{k}", "table": t} for k, t in enumerate(tables, start=1)]))
    return str(path)


def test_new_magmas_settle_what_they_refute(results, tmp_path, capsys):
    main([str(results), "--add", magmas(tmp_path / "new.json", LEFT_ZERO, SEMILATTICE, CONSTANT),
          "--json", str(tmp_path / "open.json")])
    out = capsys.readouterr().out
    assert "4 laws, 10 sets closed under the proved implications" in out
    assert "accepted undecided implications" not in out
    assert "N1 (size 2): refutes " in out and "N3 (size 2): refutes none that is open" in out
    # What holds but is not proved is left: E4 ∧ E5 => E43, E4 ∧ E43 => E5 and its dual.
    assert "Open: 3 implications (2 up to duality) with a single law as conclusion, with 3 premises (2 up to duality)." in out
    assert "Theories: between 7 and 10." in out
    assert "† prove all of these (2), and everything open is proved" in out
    assert "‡ refute all of these (2), and everything open is refuted" in out
    assert re.search(r"^  1\. †‡ Eq4: .* ∧ Eq5: .*  =>  Eq43: .*   \(1 open law\)$", out, re.MULTILINE)
    entries = json.loads((tmp_path / "open.json").read_text())
    assert [(e["premise"], e["closure"], e["open"], e["weakest"], e["basis"], e["dual"]) for e in entries] == [
        ([4, 5], [3, 4, 5], [43], [43], True, 0),
        ([4, 43], [3, 4, 43], [5], [5], True, 2),
        ([5, 43], [3, 5, 43], [4], [4], True, 1),
    ]


def test_the_list_is_the_one_that_verify_checks(results, tmp_path, capsys):
    main([str(results), "--json", str(tmp_path / "open.json")])
    index = {f"Eq{law['id']}": k for k, law in enumerate(LAWS)}
    open_sets = read_open(tmp_path / "open.json", index)
    constant = (0b1000, 0b0111)
    assert check_open_closure_systems(4, [constant], [(0b0010, 0b0001), (0b0100, 0b0001)], open_sets) == (
        10, 10 - len(open_sets))


def test_certificates_count_as_proofs(results, tmp_path, capsys):
    e4, e5, e43 = "x = (x * y)", "x = (y * x)", "(x * y) = (y * x)"
    certificates = [
        {"premise": [e4, e43], "conclusion": e5, "terms": ["x", "(x * y)", "(y * x)"], "by": ["h0", "h1"]},
        {"premise": [e4, e5], "conclusion": e43, "terms": ["(x * y)", "x", "(y * x)"], "by": ["h0", "h1"]},
    ]
    path = tmp_path / "certificates.jsonl"
    path.write_text("\n".join(map(json.dumps, certificates)))
    new = magmas(tmp_path / "new.json", LEFT_ZERO, SEMILATTICE)
    main([str(results), "--certificates", str(path), "--add", new])
    out = capsys.readouterr().out
    # E4 ∧ E5, E4 ∧ E43 and the dual now all have the closure of all laws.
    assert "Nothing is open" in out and "Theories: 7." in out

    certificates[0]["by"] = ["h0", "h0"]
    path.write_text(json.dumps(certificates[0]))
    with pytest.raises(SystemExit):
        main([str(results), "--certificates", str(path)])
    assert "does not follow" in capsys.readouterr().err


def test_a_magma_violating_a_proved_implication_is_an_error(results, tmp_path, capsys):
    rows = tmp_path / "rows.json"
    rows.write_text(json.dumps([{"name": "wrong", "premise": [], "positive": [4], "negative": [3]}]))
    with pytest.raises(SystemExit) as stop:
        main([str(results), "--add", str(rows)])
    assert stop.value.code == 1
    assert "wrong of " in (err := capsys.readouterr().err) and "Eq3: x = (x * x)" in err


def test_magmas_outside_the_class_are_left_out(results, tmp_path, capsys):
    settings = (results / "settings.toml").read_text().replace("axiom = []", "axiom = [43]")
    (results / "settings.toml").write_text(settings)
    (results / "implications.json").write_text(json.dumps([{"premise": [], "conclusion": [43], "source": "background"}]))
    main([str(results), "--add", magmas(tmp_path / "new.json", LEFT_ZERO, SEMILATTICE)])
    assert "left out, since they violate an axiom or have no identity: N1 (size 2)" in capsys.readouterr().out


def test_without_settings_the_equations_are_given(results, tmp_path, capsys):
    (results / "settings.toml").unlink()
    with pytest.raises(SystemExit):
        main([str(results)])
    assert "give the equations file" in capsys.readouterr().err
    laws, found, _ = read_results(results, tmp_path / "laws.json")
    assert laws.names == ["Eq3", "Eq4", "Eq5", "Eq43"] and found.closed_sets == 10
    main([str(results), "--equations", str(tmp_path / "laws.json")])
    assert "may never have been put to its provers" in capsys.readouterr().out


def test_the_law_to_refute_is_named_where_it_is_not_the_conclusion(results, capsys):
    (results / "implications.json").write_text(json.dumps([
        {"premise": [4], "conclusion": [3], "source": "confirmed"},
        {"premise": [5], "conclusion": [3], "source": "mapped"},
    ]))
    (results / "partial_context.cxt").write_text("B\n\n0\n4\n\nEq3\nEq4\nEq5\nEq43\n")
    main([str(results)])
    lines = capsys.readouterr().out.splitlines()
    # E43 => E4 ∧ E5 entails E43 => E3, the weakest with this premise.
    (line,) = [line for line in lines if re.match(r" *\d+\. .. Eq43: [^∧]*  =>", line)]
    assert "=>  Eq4: x = (x * y) ∧ Eq5: x = (y * x)" in line and "to refute: Eq3: x = (x * x))" in line


def test_what_z3_confirmed_in_an_earlier_version_is_not_taken_for_proved_silently(results, capsys):
    settings = results / "settings.toml"
    settings.write_text(settings.read_text() + 'expert = "z3"\n')
    main([str(results)])
    assert "its expert proves nothing" in capsys.readouterr().out
    settings.write_text(settings.read_text().replace('expert = "z3"', 'expert = "vampire"'))
    main([str(results)])
    assert "proves nothing" not in capsys.readouterr().out
