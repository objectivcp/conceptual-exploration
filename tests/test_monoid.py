"""Unit tests for monoid laws read as semigroup laws, and for the monoid
settings of the truncated free semigroups and the Vampire expert."""

import json
import shutil
from pathlib import Path

import pytest

from conceptual_exploration import Implication
from explorations.equational_theories.free_semigroup import Truncated, truncated_countermodels, words
from explorations.equational_theories.magma import ETP, Equation, Magma
from explorations.equational_theories.monoid import (
    deletions,
    monoid_inputs,
    rees_matrix_monoid,
    renamed,
    unit_law,
    unit_words,
)
from explorations.equational_theories.certify import found_implications
from explorations.equational_theories.semigroup import text
from explorations.equational_theories.vampire import VampireExpert, ladr_problem, tptp_problem

ASSOCIATIVITY = Equation.parse("x * (y * z) = (x * y) * z")
law = lambda text: Equation.parse(text)
DIRECTORY = Path(__file__).parent.parent / "explorations" / "equational_theories"


def test_deletions_send_variables_to_one():
    # xyz = yxz gives xy = yx (z = 1); x = 1 and y = 1 make the sides equal.
    assert list(deletions((0, 1, 2), (1, 0, 2))) == [((0, 1), (1, 0))]
    # x = yyx gives 1 = yy (x = 1).
    assert list(deletions((0,), (1, 1, 0))) == [((), (1, 1))]


def test_the_laws_one_equals_w_are_closed_under_reversal():
    found = unit_words(6)
    # x^6; two variables, of which the second occurs 2 to 4 times among the
    # last five letters; three variables twice each, up to renaming.
    assert len(found) == 1 + 10 + 10 + 5 + 90 // 6
    assert {renamed(w[::-1]) for w in found} == set(found)
    assert text(unit_law((0, 0, 1, 1))) == "x = yyzzx"
    assert text(unit_law((0, 0, 1, 1), left=False)) == "x = xyyzz"


def test_a_monoid_and_one_adjoined():
    zero = Magma(1, ((0,),))
    assert zero.identity() == 0
    monoid = zero.with_identity()
    assert monoid.table == ((0, 0), (0, 1)) and monoid.identity() == 1
    brandt = rees_matrix_monoid(((1, 0), (0, 1)), "B2")
    assert brandt.name == "B2^1" and brandt.size == 6 and brandt.identity() == 5
    assert brandt.holds(ASSOCIATIVITY) and brandt.holds(law("(x * x) * (y * y) = (y * y) * (x * x)"))
    assert not brandt.holds(law("x * (y * x) = x * (y * (x * (y * x)))"))


def test_truncated_free_monoids_send_variables_to_the_empty_word():
    # Among monoids xyz = yxz implies xy = yx (z = 1), among semigroups not.
    premise = words(law("x * (y * z) = y * (x * z)"))
    monoid = Truncated([premise], 2, 3, monoid=True)
    assert monoid.at_generators((0, 1)) == monoid.at_generators((1, 0)) != monoid.zero
    assert monoid.element("") != monoid.zero
    semigroup = Truncated([premise], 2, 3)
    assert semigroup.at_generators((0, 1)) != semigroup.at_generators((1, 0))
    assert truncated_countermodels([ASSOCIATIVITY, law("x * (y * z) = y * (x * z)")], [law("x * y = y * x")], 500,
                                   monoid=True) == []
    # x^2 = x^3 does not give x = x^2: {1, a, 0}, a monoid.
    [model] = truncated_countermodels([ASSOCIATIVITY, law("x * x = x * (x * x)")], [law("x = x * x")], 500,
                                      monoid=True)
    assert model.identity() is not None and model.size == 3


def test_the_problems_among_monoids_have_the_identity():
    assert tptp_problem([ASSOCIATIVITY], [law("x = x")], identity=True).startswith(
        "fof(identity, axiom, ![X]: (m(e,X) = X & m(X,e) = X)).\n")
    assert "e * x = x.\nx * e = x." in ladr_problem([ASSOCIATIVITY], law("x = x"), identity=True)
    assert "identity" not in tptp_problem([ASSOCIATIVITY], [law("x = x")])


@pytest.mark.skipif(shutil.which("vampire") is None, reason="Vampire not installed")
def test_the_expert_among_monoids():
    commutative = law("x * y = y * x")
    left = law("x * (y * z) = y * (x * z)")
    question = Implication(frozenset({ASSOCIATIVITY, left}), frozenset({commutative}))
    expert = VampireExpert(initial_magmas=[], prove_time_limit=5, model_time_limit=5, identity=True)
    assert expert.validate(question) is None and expert.last_status == "proved"
    # Among semigroups a model refutes it; among monoids the converse holds.
    assert VampireExpert(initial_magmas=[], prove_time_limit=5, model_time_limit=5).validate(question) is not None
    idempotent = law("x = x * x")
    answer = expert.validate(Implication(frozenset({ASSOCIATIVITY, commutative}), frozenset({idempotent})))
    assert answer is not None and answer.object.identity() is not None


def test_the_monoid_inputs():
    semigroup = json.loads((DIRECTORY / "equations_semigroup5.json").read_text())
    implications = found_implications(DIRECTORY / "results" / "semigroup5_truncated_seeded" / "implications.json")
    entries, background = monoid_inputs(semigroup, implications)
    assert len(entries) == len(semigroup) + 56
    equations = [Equation.parse(e["equation"]) for e in entries]
    ETP.get_duality_mapping(equations, associative=True)
    ident = {member: e.get("id", e.get("name")) for e in semigroup for member in e["class"]}
    pairs = {(tuple(i["premise"]), tuple(i["conclusion"])) for i in background}
    # xyz = yxz implies xy = yx, by deletion; x = yyyyyy implies 1 = y^6.
    assert ((ident["xyz = yxz"],), (ident["xy = yx"],)) in pairs
    assert ((ident["x = yyyyyy"],), ("x = yyyyyyx",)) in pairs
    # Every monoid of the B2^1 kind satisfies the background.
    brandt = rees_matrix_monoid(((1, 0), (0, 1)), "B2")
    by_ident = {e.get("id", e.get("name")): eq for e, eq in zip(entries, equations)}
    holds = {k: brandt.holds(eq) for k, eq in by_ident.items() if k in {p for i in background for p in i["premise"] + i["conclusion"]}}
    assert all(not all(holds[p] for p in i["premise"]) or all(holds[c] for c in i["conclusion"]) for i in background)


def test_laws_read_as_monoid_laws():
    from explorations.equational_theories.monoid import law_text, monoid_form, monoid_laws, monoid_order, satisfies
    # z = w z and z = z w are 1 = w; x = yxy is not of that form.
    assert law_text(monoid_form((0,), (1, 1, 2, 2, 1, 2, 0))) == "1 = x²y²xy"
    assert law_text(monoid_form((0,), (0, 1, 1))) == "1 = x²"
    assert law_text(monoid_form((0,), (1, 0, 1))) == "x = yxy"
    assert monoid_order(((), (0, 0, 0, 0, 0, 0))) == 5
    # The 3,284 semigroup laws and the 278 laws 1 = w with |w| <= 6.
    assert len(monoid_laws(5)) == 3284 + 278
    z2 = ((0, 1), (1, 0))
    assert satisfies(z2, ((), (0, 0))) and not satisfies(z2, ((0,), (0, 0)))


def test_inputs_from_classes_are_closed_under_duality():
    from explorations.equational_theories.monoid import class_inputs, collapses, monoid_key
    law = lambda u, v: {"law": "", "words": [list(u), list(v)], "order": 0}
    # Classes of a few monoid laws: x = x; 1 = x; x = x² with x = x³y... ; 1 = x²;
    # xy = yx with xyz = yxz; and the dual pair xy = xyx, xy = yxy.
    data = {"classes": [
        [law((0,), (0,))],
        [law((), (0,))],
        [law((0,), (0, 0))],
        [law((), (0, 0)), law((0,), (1, 1, 0))],
        [law((0, 1), (1, 0)), law((0, 1, 2), (1, 0, 2))],
        [law((0, 1), (0, 1, 0))],
        [law((0, 1), (1, 0, 1))],
    ]}
    entries, background = class_inputs(data)
    equations = [Equation.parse(e["equation"]) for e in entries]
    ETP.get_duality_mapping(equations, associative=True)
    names = {e.get("monoid_class"): e["name"] for e in entries if "monoid_class" in e}
    # 1 = x² is its own reversal: z = z²... both ways round, given as equivalent.
    assert sum(e.get("monoid_class") == 3 for e in entries) == 2
    pairs = {(tuple(i["premise"]), tuple(i["conclusion"])) for i in background}
    # Sending y to 1 in xy = xyx gives x = x².
    assert ((names[5],), (names[2],)) in pairs
    assert collapses(monoid_key((0, 0), (0, 1)))


def test_verify_enumerates_the_monoid_laws():
    from explorations.equational_theories.certificates import word_law
    from explorations.equational_theories.monoid import monoid_laws as generated
    from explorations.equational_theories.verify import law_key, monoid_laws, monoid_order
    keys = monoid_laws(5)
    nontrivial = {key for key in keys if key[0] != key[1]}
    # Those of monoid.py, x = x aside, enumerated independently.
    assert len(nontrivial) == len(generated(5)) - 1
    assert law_key(word_law("1 = xx"), True) in keys and law_key(word_law("1 = xxxxxxx"), True) not in keys
    # z = w z reads as 1 = w; x = yxy is not of that form.
    assert monoid_order(word_law("x = yyx")) == 1 and monoid_order(word_law("x = yxy")) == 2
    assert monoid_order(word_law("x = yyyyyyx")) == 5


def test_monoids_are_placed_among_the_varieties():
    from explorations.equational_theories.monoid import parse_law_text, place, placements, satisfied_classes, variety_of
    assert parse_law_text("1 = x²y") == ((), (0, 0, 1)) and parse_law_text("xyxy = xy²x") == ((0, 1, 0, 1), (0, 1, 1, 0))
    order5 = json.loads((DIRECTORY / "results" / "monoid5" / "varieties.json").read_text(encoding="utf-8"))
    group, semilattice = [[0, 1], [1, 0]], [[0, 1], [1, 1]]
    assert place(order5, group)["laws"] == ["1 = x²"] and place(order5, semilattice)["laws"] == ["xy = yx²"]
    assert place(order5, [[0]])["laws"] == ["1 = x"]
    assert variety_of(order5, satisfied_classes(order5, group) & satisfied_classes(order5, semilattice))["laws"] == ["xy = yx³"]
    with pytest.raises(ValueError, match="no identity"):
        place(order5, [[0, 0], [0, 0]])
    # Lee's pseudo-complex monoid E = <a, g | a³ = 0, g² = 1, ag = a, ga² = a²> (0, a², ga, a, 1, g): its laws of
    # order at most 6 define the variety containing those of its 19 subvarieties.
    order6 = json.loads((DIRECTORY / "results" / "monoid6" / "varieties.json").read_text(encoding="utf-8"))
    e = [[0] * 6, [0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 3, 3], [0, 1, 2, 3, 4, 5], [0, 1, 3, 2, 5, 4]]
    assert place(order6, e)["laws"] == ["x²y = yx²", "x³ = x⁵", "xyxy = xy²x"]
    assert placements(order6, [("E", e), ("Z2", group)], join=True).splitlines()[-1].startswith("together (E, Z2): V1636")
