"""Unit tests for the implications an exploration leaves open."""

import random
from itertools import combinations

import pytest

from conceptual_exploration import (
    Expert, Implication, ObjectConflict, OpenImplications, PartialObject, Undecided, explore_in_rounds)

ATTRIBUTES = ["a", "b", "c", "d", "e"]


def subsets(attributes):
    return [frozenset(s) for r in range(len(attributes) + 1) for s in combinations(attributes, r)]


def closure(attributes, implications):
    result, changed = set(attributes), True
    while changed:
        changed = False
        for premise, conclusion in implications:
            if premise <= result and not conclusion <= result:
                result |= conclusion
                changed = True
    return frozenset(result)


def whole(name, row, attributes=ATTRIBUTES):
    return PartialObject(name, set(row), set(attributes) - set(row))


def rotate(attribute):
    """A symmetry of order 3 on a, b, c."""
    return {"a": "b", "b": "c", "c": "a"}.get(attribute, attribute)


def swap(attribute):
    return {"a": "b", "b": "a"}.get(attribute, attribute)


def random_case(rng, symmetries):
    """Implications, some of the sets closed under them as objects, partly
    known, and by brute force the closed premises with their open attributes."""
    implications = [(frozenset(rng.sample(ATTRIBUTES, rng.randint(1, 2))), frozenset(rng.sample(ATTRIBUTES, 1)))
                    for _ in range(rng.randint(0, 3))]
    images = set(implications)
    while True:
        more = {tuple(frozenset(map(s, side)) for side in i) for i in images for s in symmetries} - images
        if not more:
            break
        images |= more
    closed = [s for s in subsets(ATTRIBUTES) if closure(s, images) == s]
    objects = []
    for k, row in enumerate(rng.sample(closed, rng.randint(0, len(closed) - 1))):
        known = set(rng.sample(ATTRIBUTES, rng.choice([3, 5, 5])))
        objects.append(PartialObject(k, set(row) & known, known - row))
    rows = {(frozenset(o.positive), frozenset(o.negative)) for o in objects}
    while True:
        more = {tuple(frozenset(map(s, side)) for side in r) for r in rows for s in symmetries} - rows
        if not more:
            break
        rows |= more

    def refuted(premise, attribute):
        # No closed set could be the object and satisfy the implication.
        return any(premise <= closure(has, images) and closure(closure(has, images) | {attribute}, images) & lacks
                   for has, lacks in rows)
    unsettled = {s: opened for s in closed
                 if (opened := frozenset(a for a in ATTRIBUTES if a not in s and not refuted(s, a)))}
    return [Implication(p, c) for p, c in implications], images, objects, closed, unsettled


@pytest.mark.parametrize("symmetries", [[], [swap], [rotate, swap]])
def test_the_lists_agree_with_their_definitions(symmetries):
    rng = random.Random(len(symmetries))
    some_open = 0
    for _ in range(150):
        implications, images, objects, closed, unsettled = random_case(rng, symmetries)
        found = OpenImplications(ATTRIBUTES, implications, objects, symmetries)
        assert found.closed_sets == len(closed)
        assert {p.closure: p.open for p in found.premises} == unsettled
        assert found.count() == sum(map(len, unsettled.values()))
        some_open += bool(unsettled)
        pairs = [(p.closure, a) for p in found.premises for a in p.open]
        orbits = set()
        for closed_set, attribute in pairs:
            orbit, waiting = {(closed_set, attribute)}, [(closed_set, attribute)]
            while waiting:
                premise, b = waiting.pop()
                for s in symmetries:
                    image = frozenset(map(s, premise)), s(b)
                    if image not in orbit:
                        orbit.add(image)
                        waiting.append(image)
            orbits.add(frozenset(orbit))
        assert found.count(up_to_symmetry=True) == len(orbits)
        for p in found.premises:
            assert closure(p.premise, images) == p.closure
            assert all(closure(p.premise - {a}, images) != p.closure for a in p.premise)
            assert p.conclusion <= p.open <= closure(p.closure | p.conclusion, images)
            assert all(not p.conclusion <= closure(p.closure | p.conclusion - {a}, images) for a in p.conclusion)
            first = found.premises[p.orbit]
            assert first.orbit == p.orbit and len(first.closure) == len(p.closure)
            assert (first.in_basis, len(first.weakest)) == (p.in_basis, len(p.weakest))

        # The basis entails every open implication, and none is entailed by the others.
        basis = [(p.closure, p.conclusion) for p in found.premises if p.in_basis]
        assert all(a in closure(premise, [*images, *basis]) for premise, a in pairs)
        if all(len(o.positive) + len(o.negative) == len(ATTRIBUTES) for o in objects):
            for k, (premise, conclusion) in enumerate(basis):
                assert not conclusion <= closure(premise, [*images, *basis[:k], *basis[k + 1:]])

        # Refuting the weakest refutes every open implication; leaving one of them out does not.
        weakest = [p for p in found.premises if p.weakest]
        for p in weakest:
            larger = [s for s in closed if p.closure < s]
            assert p.weakest == frozenset(ATTRIBUTES).intersection(*larger) - p.closure
        for left_out in [None, *{p.orbit for p in weakest}]:
            after = OpenImplications(ATTRIBUTES, implications, objects, symmetries)
            for k, p in enumerate(weakest):
                if p.orbit != left_out:
                    # What is certain about a counterexample to the implication.
                    after.add(PartialObject(("new", k), p.premise, {min(p.weakest)}))
            assert (after.count() == 0) == (left_out is None)
    assert some_open > 50


def test_a_new_object_changes_the_lists_as_if_it_had_been_known():
    rng = random.Random(5)
    for _ in range(100):
        implications, images, objects, closed, unsettled = random_case(rng, [swap])
        new = whole("new", rng.choice(closed))
        found = OpenImplications(ATTRIBUTES, implications, objects, [swap])
        before, refuted = found.count(), found.refuted_by(new)
        assert all(i.conclusion <= unsettled[i.premise] for i in refuted)
        found.add(new)
        assert found.count() == before - sum(len(i.conclusion) for i in refuted)
        assert found.refuted_by(new) == []
        assert found.premises == OpenImplications(ATTRIBUTES, implications, [*objects, new], [swap]).premises


def test_refuting_an_implication_of_the_basis_can_leave_weaker_ones():
    # Nothing is known: 0 -> a, b is the basis, a -> b and b -> a are the weakest.
    found = OpenImplications("ab", [])
    assert [(p.closure, p.open, p.in_basis, p.weakest) for p in found.premises] == [
        (set(), {"a", "b"}, True, set()), ({"a"}, {"b"}, False, {"b"}), ({"b"}, {"a"}, False, {"a"})]
    found.add(whole("none", "", "ab"))
    assert [(p.closure, p.in_basis) for p in found.premises] == [({"a"}, True), ({"b"}, True)]
    found.add(whole("a", "a", "ab"))
    found.add(whole("b", "b", "ab"))
    assert found.premises == [] and found.count() == 0


def test_deciding_both_lists_need_not_settle_everything():
    found = OpenImplications("abc", [])
    assert [p.closure for p in found.premises if p.in_basis] == [set()]
    assert {(p.closure, *p.weakest) for p in found.premises if p.weakest} == {
        (frozenset("ab"), "c"), (frozenset("ac"), "b"), (frozenset("bc"), "a")}
    # The basis refuted and the weakest proved: a -> b, for one, stays open.
    found = OpenImplications("abc", [Implication("ab", "c"), Implication("ac", "b"), Implication("bc", "a")],
                             [whole("none", "", "abc")])
    assert {p.closure: p.open for p in found.premises} == {
        frozenset("a"): set("bc"), frozenset("b"): set("ac"), frozenset("c"): set("ab")}


def test_an_implication_of_the_basis_can_be_entailed_by_another_one():
    # The objects satisfy a -> b and a, c -> d. The basis has a, b, c -> d, which a, c -> d entails.
    rows = ["", "b", "c", "d", "ab", "bc", "bd", "cd", "abd", "bcd", "abcd"]
    found = OpenImplications("abcd", [], [whole(k, row, "abcd") for k, row in enumerate(rows)])
    assert [(p.closure, p.conclusion) for p in found.premises if p.in_basis] == [
        (set("a"), set("b")), (set("abc"), set("d"))]
    assert "d" in next(p.open for p in found.premises if p.closure == set("ac"))


def test_a_finished_exploration_leaves_nothing_open():
    found = OpenImplications("abc", [Implication("a", "b")], [whole(k, s, "abc") for k, s in enumerate(["b", "ab", "bc", "c", ""])])
    assert (found.closed_sets, found.count(), found.premises) == (6, 0, [])


def test_what_contradicts_the_implications_is_refused():
    found = OpenImplications("abc", [Implication("a", "b"), Implication("b", "c")])
    with pytest.raises(ObjectConflict) as conflict:
        found.refuted_by(PartialObject("o", {"a"}, {"c"}))
    assert (conflict.value.object, conflict.value.attributes) == ("o", {"c"})
    with pytest.raises(ValueError, match="Not among the attributes: z"):
        found.add(PartialObject("o", {"z"}, set()))
    with pytest.raises(ValueError, match="permute"):
        OpenImplications("abc", [], symmetries=[lambda a: "a"])


class Unsure(Expert):
    """Knows the objects of `world` but decides nothing with more than one
    attribute in the premise."""

    def __init__(self, world):
        self.world = world

    def validate(self, implication, attributes=None):
        if len(implication.premise) > 1:
            return Undecided()
        for name, row in enumerate(self.world):
            if implication.premise <= row and not implication.conclusion <= row:
                return whole(name, row, "abcd")
        return None


def test_an_exploration_rejecting_tentatively_leaves_open_what_it_rejected():
    world = [set(), {"a"}, {"b"}, {"c"}, {"d", "a"}, {"a", "b", "c"}]
    base = explore_in_rounds("abcd", Unsure(world), undecided="reject").base
    found = OpenImplications.of(base)
    asked = {(frozenset(base.trusted_implications.closure(i.premise)), a)
             for i in base.tentative_implications for a in i.conclusion}
    assert found.count() > 0
    assert {(p.closure, a) for p in found.premises for a in p.open} == asked
