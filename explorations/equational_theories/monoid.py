"""Monoid laws as semigroup laws read in monoids, and the input of an
exploration of the monoid laws of order at most five.

Among monoids, u = v holds exactly when u z = v z does, for a variable z not
in the law (z = 1 gives back u = v), so every monoid law is a semigroup law
read in monoids, 1 = w being z = w z. An exploration of semigroup laws whose
objects are monoids and whose provers know the identity (explore.py
--identity) is therefore one of monoid laws. The order of a monoid law is the
number of operations in its two sides, the empty word 1 having none: for
u = v with both sides non-empty, its order as a semigroup law; for 1 = w,
len(w) - 1.

The monoid laws of order at most five are the semigroup laws of order at most
five and the laws 1 = w with w of six letters. Laws equivalent among
semigroups are equivalent among monoids, so the laws are those of the
exploration of the semigroup laws of order at most five, one of each class
(equations_semigroup5.json), and the laws 1 = w with w of six letters in which
every variable occurs at least twice: sending the variables but one that
occurs once to 1 gives 1 = x, which only the trivial monoid satisfies. For
duality, 1 = w is written z = w z and its dual 1 = w' (w' the reversal of w)
z = z w'; when w' is w up to renaming, both are taken, given as equivalent.

The background is

1. the implications of the exploration of the semigroup laws, which hold in
   all semigroups and so in all monoids;
2. deletions: among monoids, a law implies the law obtained by sending some
   of its variables to 1. For every semigroup law of order at most five, not
   only those taken, and every set of its variables, the law taken from its
   class implies the law taken for the deletion; likewise for the laws
   1 = w taken.

The seeds are the monoids of at most a few elements, enumerated by Mace4; the
6-element monoids B_2^1 and A_2^1, whose monoid varieties have continuum many
subvarieties (Jackson and Lee); and the monoids among the semigroups given,
such as the seeds and the context of the semigroup exploration, together with
S^1 for each of them.

Run as

    monoid.py inputs \\
        --semigroup-equations equations_semigroup5.json \\
        --semigroup-implications results/semigroup5_truncated_seeded/implications.json \\
        --semigroups seeds_semigroup5.json results/semigroup5_truncated_seeded/magmas.json

to write equations_monoid5.json, background_monoid5.json and seeds_monoid5.json,
and, after the exploration,

    monoid.py report results/monoid5

to write results/monoid5/varieties.md, and the same as varieties.json: the classes of the monoid laws, each
with its simplest law, and the varieties, each with an irredundant set of
laws defining it, its maximal subvarieties and monoids generating it, as far
as the laws tell (see `report`). Then

    monoid.py place results/monoid5/varieties.json FILE...

gives the variety that the laws of each monoid of the files define (see `place`).
"""

from __future__ import annotations

import argparse
import json
import shutil
import time
from collections.abc import Iterable, Sequence
from functools import lru_cache
from itertools import combinations, product
from math import lcm
from pathlib import Path

from explorations.equational_theories.certify import found_implications
from explorations.equational_theories.constructions import compact, entry as magma_entry
from explorations.equational_theories.magma import ETP, Equation, Magma
from explorations.equational_theories.semigroup import (
    Law,
    Word,
    canonical,
    classes as law_classes,
    equation,
    evaluate,
    heisenberg_group,
    jordan_group,
    isomorphism_form,
    mace4_model,
    merged,
    parse_law,
    settle,
    sort_key,
    vampire_status,
    ASSOCIATIVITY,
    ASSOCIATIVITY_NUMBER,
    VARIABLES,
    Evaluator,
    law_of,
    laws,
    small_semigroups,
    text,
)
from explorations.equational_theories.vampire import VampireExpert, parse_mace4_model
from explorations.equational_theories.verify import object_tables, read_context

# A variable no law of order at most five uses, standing for z in z = w z.
FRESH = 9


def renamed(word: Sequence[int]) -> Word:
    """The word with its variables numbered by first occurrence."""
    names: dict[int, int] = {}
    return tuple(names.setdefault(c, len(names)) for c in word)


def unit_law(word: Sequence[int], left: bool = True) -> Law:
    """1 = w as a semigroup law: z = w z, or z = z w if not `left`."""
    return canonical((FRESH,), tuple(word) + (FRESH,) if left else (FRESH,) + tuple(word))


def deletions(u: Sequence[int], v: Sequence[int]) -> Iterable[tuple[Word, Word]]:
    """The laws u = v implies among monoids by sending some of its variables
    to 1, as pairs of words, either of which may be empty; neither the law
    itself nor those whose sides become equal."""
    present = sorted(set(u) | set(v))
    for k in range(1, len(present) + 1):
        for gone in combinations(present, k):
            a = tuple(c for c in u if c not in gone)
            b = tuple(c for c in v if c not in gone)
            if a != b:
                yield a, b


def unit_words(length: int) -> list[Word]:
    """The words w of the given length, up to renaming, in which every
    variable occurs at least twice: the laws 1 = w not equivalent to 1 = x."""
    found = set()
    for word in product(range(length), repeat=length):
        word = renamed(word)
        if all(word.count(c) >= 2 for c in set(word)):
            found.add(word)
    return sorted(found)


def monoid_inputs(
        semigroup_entries: Sequence[dict],
        semigroup_implications: Sequence[dict],
        unit_length: int = 6,
) -> tuple[list, list]:
    """The laws and the background implications of an exploration of the
    monoid laws: those of the semigroup exploration whose laws are
    `semigroup_entries` (as in equations_semigroup5.json, each with its
    class) and whose implications.json is `semigroup_implications`, and the
    laws 1 = w with w of `unit_length` letters; see the module's docstring."""
    ident = lambda entry: entry.get("id", entry.get("name"))
    taken: dict[str, int | str] = {}
    for entry in semigroup_entries:
        for member in entry["class"]:
            taken.setdefault(member, ident(entry))
    max_order = max(len(u) + len(v) - 2 for u, v in map(parse_law, taken))
    if unit_length != max_order + 1:
        raise ValueError(f"The laws 1 = w of order {max_order} have {max_order + 1} letters, not {unit_length}")

    entries = list(semigroup_entries)
    background: dict[tuple, dict] = {}

    def add(premise: Sequence, conclusion: Sequence) -> None:
        premise = sorted(set(premise), key=str)
        conclusion = sorted(set(conclusion) - set(premise), key=str)
        if conclusion:
            background.setdefault((tuple(premise), tuple(conclusion)), {"premise": premise, "conclusion": conclusion})

    # The laws 1 = w with w of unit_length letters, closed under duality.
    unit: dict[Word, str] = {}
    for word in unit_words(unit_length):
        if word in unit:
            continue
        reverse = renamed(word[::-1])
        if reverse == word:
            laws = [unit_law(word), unit_law(word, left=False)]
            unit[word] = text(laws[0])
            add([text(laws[0])], [text(laws[1])])
            add([text(laws[1])], [text(laws[0])])
        else:
            laws = [unit_law(word), unit_law(reverse, left=False)]
            unit[word], unit[reverse] = text(laws[0]), text(laws[1])
        for law in laws:
            meaning = "1 = " + "".join("xyzwuvtsrq"[c] for c in (word if law == laws[0] else reverse))
            entries.append({"name": text(law), "equation": str(equation(law)), "class": [], "monoid": meaning})
    trivial = taken[text(((0,), (1,)))]

    def target(a: Word, b: Word) -> int | str | None:
        """The law taken for a = b, either side possibly empty; None for a
        trivial law."""
        if a == b:
            return None
        if a and b:
            return taken[text(canonical(a, b))]
        word = renamed(a or b)
        if len(word) < unit_length:
            return taken[text(unit_law(word))]
        if len(word) > unit_length:
            raise ValueError(f"1 = {word} is beyond the laws")
        return unit.get(word, trivial)

    for member, attribute in taken.items():
        u, v = parse_law(member)
        for a, b in deletions(u, v):
            conclusion = target(a, b)
            if conclusion is not None:
                add([attribute], [conclusion])
    for word, attribute in unit.items():
        for a, b in deletions((), word):
            conclusion = target(a, b)
            if conclusion is not None:
                add([attribute], [conclusion])
    for implication in semigroup_implications:
        add(implication["premise"], implication["conclusion"])
    return entries, list(background.values())


def rees_matrix_monoid(sandwich: Sequence[Sequence[int]], name: str) -> Magma:
    """S^1 for the Rees matrix semigroup over the trivial group with the
    given 0-1 sandwich matrix P: the pairs (i, j) and a zero, with
    (i, j)(k, l) = (i, l) if P[j][k] = 1 and 0 otherwise, named `name`^1."""
    n = len(sandwich)
    pairs = [(i, j) for i in range(n) for j in range(n)]
    zero = len(pairs)
    times = lambda a, b: pairs.index((a[0], b[1])) if sandwich[a[1]][b[0]] else zero
    table = tuple(tuple(times(a, b) for b in pairs) + (zero,) for a in pairs) + ((zero,) * (zero + 1),)
    return Magma(zero + 1, table, name=name).with_identity()


def monoid_seeds(small_size: int, semigroups: Iterable[Magma]) -> list[Magma]:
    """The monoids of at most `small_size` elements, B_2^1 and A_2^1, and
    for each semigroup given, S^1 and S itself if it is a monoid; each
    table once."""
    found = small_semigroups(small_size, identity=True)
    found += [
        rees_matrix_monoid(((1, 0), (0, 1)), "B2"),
        rees_matrix_monoid(((1, 1), (1, 0)), "A2"),
    ]
    for semigroup in semigroups:
        if semigroup.identity() is not None:
            found.append(semigroup)
        found.append(semigroup.with_identity())
    tables: dict[tuple, Magma] = {}
    for magma in found:
        # Relabelling bigger tables takes too long; a duplicate is harmless.
        form = isomorphism_form(magma.table) if magma.size <= 6 else magma.table
        tables.setdefault(form, Magma(magma.size, form, name=magma.name))
    return list(tables.values())


SUPERSCRIPTS = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def word_text(word: Sequence[int]) -> str:
    """The word with letters for its variables and exponents for runs, such
    as x²yx, and 1 for the empty word."""
    if not word:
        return "1"
    parts, k = [], 0
    while k < len(word):
        j = k
        while j < len(word) and word[j] == word[k]:
            j += 1
        parts.append(VARIABLES[word[k]] + (str(j - k).translate(SUPERSCRIPTS) if j > k + 1 else ""))
        k = j
    return "".join(parts)


def monoid_form(u: Word, v: Word) -> tuple[Word, Word]:
    """The law u = v as it reads among monoids: 1 = w for z = w z or
    z = z w with z not in w, u = v otherwise; renamed."""
    for a, b in ((u, v), (v, u)):
        if len(a) == 1 and len(b) > 1 and b.count(a[0]) == 1 and a[0] in (b[0], b[-1]):
            return (), renamed(b[1:] if b[0] == a[0] else b[:-1])
    return canonical(u, v)


def monoid_order(law: tuple[Word, Word]) -> int:
    return sum(max(len(side) - 1, 0) for side in law)


def law_text(law: tuple[Word, Word]) -> str:
    return " = ".join(map(word_text, law))


def monoid_laws(max_order: int) -> list[tuple[Word, Word]]:
    """The monoid laws of order at most `max_order`, up to renaming and
    swapping sides: the semigroup laws and the laws 1 = w, as pairs of
    words, the empty word first in 1 = w."""
    units = {renamed(w) for k in range(1, max_order + 2) for w in product(range(k), repeat=k)}
    return laws(max_order) + [((), w) for w in sorted(units, key=lambda w: (len(w), w))]


def describe(table: Sequence[Sequence[int]]) -> str:
    """A few properties of a finite monoid, such as "group of exponent 3,
    non-commutative" or "commutative, x² = x³, 1 adjoined"."""
    n = len(table)
    e = next(a for a in range(n) if all(table[a][b] == b == table[b][a] for b in range(n)))
    commutative = all(table[a][b] == table[b][a] for a in range(n) for b in range(n))
    index, period = 1, 1
    for a in range(n):
        powers = [a]
        while (following := table[powers[-1]][a]) not in powers:
            powers.append(following)
        first = powers.index(following)
        index, period = max(index, first + 1), lcm(period, len(powers) - first)
    if all(any(table[a][b] == e for b in range(n)) for a in range(n)):
        return f"group of exponent {period}, {'abelian' if commutative else 'non-abelian'}"
    power = lambda k: "x" + (str(k).translate(SUPERSCRIPTS) if k > 1 else "")
    parts = ["commutative"] if commutative else []
    parts.append(f"{power(index)} = {power(index + period)}")
    if all(table[a][b] != e for a in range(n) for b in range(n) if e not in (a, b)):
        parts.append("1 adjoined")
    return ", ".join(parts)


def rows_text(table: Sequence[Sequence[int]]) -> str:
    """The table relabelled with the identity as 0, its rows as digits."""
    n = len(table)
    e = next(a for a in range(n) if all(table[a][b] == b == table[b][a] for b in range(n)))
    order = [e] + [a for a in range(n) if a != e]
    label = {a: k for k, a in enumerate(order)}
    return " ".join("".join(str(label[table[a][b]]) for b in order) for a in order)


def satisfies(table: Sequence[Sequence[int]], law: tuple[Word, Word]) -> bool:
    """Whether the monoid satisfies the law, either side possibly empty (1)."""
    n = len(table)
    e = next(a for a in range(n) if all(table[a][b] == b == table[b][a] for b in range(n)))

    def value(word: Word, assignment: Sequence[int]) -> int:
        result = e
        for c in word:
            result = table[result][assignment[c]]
        return result

    count = max(law[0] + law[1]) + 1
    return all(value(law[0], s) == value(law[1], s) for s in product(range(n), repeat=count))


def family(laws: Sequence[tuple[Word, Word]]) -> str:
    """The kind of a variety by the one-variable laws among `laws`, its
    class laws: "trivial", "group" (1 = x^k), "band" (x = x^2), "completely
    regular" (x = x^k), "aperiodic" (x^a = x^(a+1)), "periodic" (x^a = x^b)
    or "not periodic" (no such law of these orders), the first that fits."""
    powers = {(len(a), len(b)) for a, b in laws if set(a + b) == {0} and a != b}
    if any(a == b == () for a, b in laws) or ((0,), (1,)) in laws or ((), (0,)) in laws:
        return "trivial"
    if any(a == 0 for a, b in powers):
        return "group"
    if (1, 2) in powers:
        return "band"
    if any(a == 1 for a, b in powers):
        return "completely regular"
    if any(b == a + 1 for a, b in powers):
        return "aperiodic"
    return "periodic" if powers else "not periodic"


def law_attributes(equations_path: Path, classes_path: Path | None = None) -> tuple:
    """The law of the equations file each monoid law up to the order of the
    laws stands for, as a function of the law (a pair of words, either
    possibly empty), by name, and that order. With `classes_path`, the
    classes.json of `classify` the equations were written from (each entry
    with the number of its class); otherwise the equations are those of
    `monoid_inputs`, each with the semigroup laws of its class: a semigroup
    law stands for the law of its class, and 1 = w for the law of the class
    of z = w z, or the law 1 = w taken, or x = y if a variable of w occurs
    once."""
    entries = json.loads(equations_path.read_text())
    name = lambda entry: f"Eq{entry['id']}" if "id" in entry else entry["name"]
    if classes_path is not None:
        sorted_laws = json.loads(classes_path.read_text())
        class_number = {(tuple(m["words"][0]), tuple(m["words"][1])): k
                        for k, members in enumerate(sorted_laws["classes"]) for m in members}
        trivial = class_number[((), (0,))]
        first = {}
        for entry in entries:
            if "monoid_class" in entry:
                first.setdefault(entry["monoid_class"], name(entry))

        def attribute(law: tuple[Word, Word]) -> str:
            key = monoid_key(*law)
            if key not in class_number and not collapses(key):
                raise ValueError(f"{law_text(key)} is in no class")
            return first[class_number.get(key, trivial)]

        return attribute, sorted_laws["max_order"]
    taken = {member: name(entry) for entry in entries for member in entry.get("class", [])}
    unit = {renamed(tuple(VARIABLES.index(c) for c in entry["monoid"][4:])): name(entry)
            for entry in entries if "monoid" in entry}
    max_order = max(len(u) + len(v) - 2 for u, v in map(parse_law, taken))

    def attribute(law: tuple[Word, Word]) -> str:
        u, v = law
        if u and v:
            return taken[text(canonical(u, v))]
        w = renamed(u or v)
        if len(w) <= max_order:
            return taken[text(unit_law(w))]
        return unit.get(w, taken[text(((0,), (1,)))])

    return attribute, max_order


def class_lists(equations_path: Path, classes_path: Path | None = None) -> list[dict]:
    """The entries of the equations file, each with "monoid_class_laws": the
    monoid laws up to the order that it stands for (`law_attributes`), in
    words, 1 for an empty side, for `certify.py --classes` and `verify.py
    --classes`."""
    entries = json.loads(equations_path.read_text())
    attribute, max_order = law_attributes(equations_path, classes_path)
    listed: dict[str, list[str]] = {}
    for law in monoid_laws(max_order):
        words = ("1" if not side else "".join(VARIABLES[c] for c in side) for side in law)
        listed.setdefault(attribute(law), []).append(" = ".join(words))
    name = lambda entry: f"Eq{entry['id']}" if "id" in entry else entry["name"]
    return [entry | {"monoid_class_laws": listed.get(name(entry), [])} for entry in entries]


def lattice(results: Path, equations_path: Path, seeds: Sequence[Magma] = (), classes_path: Path | None = None) -> dict:
    """The classes of the monoid laws of order at most five and the
    varieties they define, from a complete exploration of them: classes are
    the laws with the same column in the context, and varieties the
    intersections of its rows.

    A class is shown by its simplest law (lowest order, fewest variables),
    with the number of monoid laws in it, up to renaming and swapping
    sides. A variety is shown by the fewest class laws defining it among
    the laws (the simplest such), its maximal subvarieties, its dual, and
    monoids generating it as far as the laws tell, that is, whose common
    laws are the variety's: the smallest of `seeds` (or of the context)
    whose laws are exactly the variety's, if there is one, and otherwise a
    few monoids of the context, whose product generates it. The laws are
    those of `equations_path`, each with the semigroup laws of its class (as
    equations_monoid5.json), or with `classes_path`, the classes.json of
    `classify`, each with the number of its class there."""
    objects, attributes, rows = read_context(results / "context.cxt")
    tables = object_tables(results)
    attribute, max_order = law_attributes(equations_path, classes_path)

    column = {a: tuple(row[j] for row in rows) for j, a in enumerate(attributes)}
    members: dict[tuple, list] = {}
    for law in monoid_laws(max_order):
        members.setdefault(column[attribute(law)], []).append(law)
    simplest = lambda law: (monoid_order(law), len(set(law[0] + law[1])), len(law_text(law)), law_text(law))
    best = {c: min((monoid_form(*law) for law in laws_of), key=simplest) for c, laws_of in members.items()}
    # By order, the laws more monoids satisfy first.
    classes = sorted(members, key=lambda c: (monoid_order(best[c]), -c.count("X"), simplest(best[c])))
    position = {c: k for k, c in enumerate(classes)}
    shown = [best[c] for c in classes]
    others = [sorted({monoid_form(*law) for law in members[c]} - {shown[k]}, key=simplest)
              for k, c in enumerate(classes)]
    dual_class = [position[column[attribute((members[c][0][0][::-1], members[c][0][1][::-1]))]] for c in classes]
    full = (1 << len(classes)) - 1
    intents = [sum(1 << k for k, c in enumerate(classes) if c[i] == "X") for i in range(len(objects))]

    def closure(laws: int) -> int:
        result = full
        for intent in intents:
            if intent & laws == laws:
                result &= intent
        return result

    closed = {full}
    for intent in intents:
        closed |= {c & intent for c in closed}
    bits = lambda mask: [k for k in range(len(classes)) if mask >> k & 1]
    varieties = sorted(closed, key=lambda c: (bin(c).count("1"), bits(c)))
    number = {c: k + 1 for k, c in enumerate(varieties)}
    always = closure(0)

    # The monoids of the context satisfying each class law: a set of laws
    # defines the variety exactly when the monoids satisfying all of them are
    # those satisfying the variety's laws.
    satisfying = [sum(1 << i for i, intent in enumerate(intents) if intent >> k & 1) for k in range(len(classes))]

    def defining(c: int) -> list[int]:
        """The fewest class laws defining the variety, the simplest such;
        beyond three, an irredundant set, dropping the most complex first.
        The largest variety, all monoids, is given by x = x."""
        if c == always:
            return bits(always)[:1]
        everyone = (1 << len(intents)) - 1
        target = everyone
        for k in bits(c):
            target &= satisfying[k]
        candidates = sorted(bits(c & ~always), key=lambda k: simplest(shown[k]))
        for count in range(1, 4):
            for chosen in combinations(candidates, count):
                common = everyone
                for k in chosen:
                    common &= satisfying[k]
                if common == target:
                    return list(chosen)
        kept = c & ~always
        for k in reversed(candidates):
            if closure(kept & ~(1 << k)) == c:
                kept &= ~(1 << k)
        return bits(kept)

    # The monoids by table, the context's first, each once.
    monoids: dict[tuple, str] = {}
    for o in objects:
        monoids.setdefault(tuple(map(tuple, tables[o])), o)
    single: dict[int, tuple] = {}
    for magma in sorted(seeds, key=lambda m: m.size):
        evaluator = Evaluator(magma.table)
        values = [evaluator.holds(encoded(law)) for law in shown]
        if None not in values:
            single.setdefault(sum(1 << k for k, value in enumerate(values) if value), magma.table)
    for o in sorted(objects, key=lambda o: len(tables[o])):
        intent = intents[objects.index(o)]
        if intent not in single or len(single[intent]) > len(tables[o]):
            single[intent] = tuple(map(tuple, tables[o]))
    extra = 0

    def generators(c: int) -> list[str]:
        nonlocal extra
        if c == full:
            return []
        if c in single:
            if single[c] not in monoids:
                extra += 1
                monoids[single[c]] = f"N{extra}"
            return [monoids[single[c]]]
        chosen, meet = [], full
        candidates = [i for i, intent in enumerate(intents) if intent & c == c]
        while meet != c:
            best_object = min(candidates, key=lambda i: (bin(meet & intents[i]).count("1"), len(tables[objects[i]])))
            chosen.append(objects[best_object])
            meet &= intents[best_object]
        return chosen

    found = []
    for c in varieties:
        above = [d for d in varieties if d != c and d & c == c]
        covers = [d for d in above if not any(e != d and e & c == c and d & e == e for e in above)]
        dual = sum(1 << dual_class[k] for k in bits(c))
        found.append({
            "id": f"V{number[c]}",
            "laws": [law_text(shown[k]) for k in defining(c)],
            "classes": [f"C{k + 1}" for k in bits(c)],
            "covers": [f"V{number[d]}" for d in sorted(covers, key=number.get)],
            "dual": f"V{number[dual]}",
            "family": family([shown[k] for k in bits(c)]),
            "commutative": bool(c >> position[column[attribute(((0, 1), (1, 0)))]] & 1),
            "generators": generators(c),
        })
    found_as = {m["name"]: m.get("found_as") or "" for m in json.loads((results / "magmas.json").read_text())}
    return {
        "max_order": max_order,
        "laws": len(monoid_laws(max_order)),
        "results": str(results),
        "classes": [
            {"id": f"C{k + 1}", "law": law_text(shown[k]), "order": monoid_order(shown[k]),
             "laws": len(members[c]), "others": [law_text(law) for law in others[k]],
             "dual": f"C{dual_class[k] + 1}", "defines": f"V{number[closure(1 << k)]}"}
            for k, c in enumerate(classes)
        ],
        "varieties": found,
        "monoids": [
            {"name": o, "size": len(table), "properties": describe(table),
             "source": found_as.get(o, "") if found_as.get(o, "").startswith(("Heisenberg", "Monomials")) else "",
             "table": rows_text(table) if len(table) <= 8 else None}
            for table, o in monoids.items()
        ],
    }


def report(data: dict) -> str:
    """The classes and varieties of `lattice`, as Markdown."""
    size = {m["name"]: m["size"] for m in data["monoids"]}
    lines = [
        f"# Monoid laws of order at most {data['max_order']}: classes and varieties",
        "",
        f"The {data['laws']:,} monoid laws of order at most {data['max_order']} (operations in both sides, "
        f"1 counting none), up to renaming and swapping sides, fall into {len(data['classes'])} classes of laws "
        f"equivalent among monoids and define {len(data['varieties'])} varieties. From {data['results']}.",
        "",
        "## Classes",
        "",
        "| class | simplest law | order | laws | other laws |",
        "|---|---|---|---|---|",
    ]
    for c in data["classes"]:
        more = ", ".join(c["others"][:3]) + (", ..." if len(c["others"]) > 3 else "")
        lines.append(f"| {c['id']} | {c['law']} | {c['order']} | {c['laws']} | {more} |")
    lines += [
        "",
        "## Varieties",
        "",
        "Largest first. Laws: the fewest class laws defining the variety among these laws. "
        "Generated by: monoids (with their sizes) whose common laws, of these, are the variety's; "
        "several are to be multiplied.",
        "",
        "| variety | laws | classes | maximal subvarieties | generated by |",
        "|---|---|---|---|---|",
    ]
    for v in data["varieties"]:
        lines.append(f"| {v['id']} | {'; '.join(v['laws']) or '(none: all monoids)'} | {len(v['classes'])} | "
                     f"{', '.join(v['covers'])} | "
                     f"{', '.join(f'{g} ({size[g]})' for g in v['generators']) or 'the trivial monoid'} |")
    lines += [
        "",
        "## Monoids",
        "",
        "M1, ... are the monoids of the context, M^op the dual of M, and N1, ... smaller monoids among the "
        "seeds; each table once. Tables up to 8 elements, row by row, the identity numbered 0.",
        "",
        "| monoid | size | properties | table |",
        "|---|---|---|---|",
    ]
    for m in data["monoids"]:
        source = f" ({m['source']})" if m["source"] else ""
        lines.append(f"| {m['name']} | {m['size']} | {m['properties']}{source} | "
                     f"{m['table'] if m['size'] <= 8 else ''} |")
    return "\n".join(lines) + "\n"


def parse_word_text(text: str) -> Word:
    """The word `word_text` writes, such as x²yx, 1 being the empty word."""
    if text == "1":
        return ()
    digits = dict(zip("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789"))
    word: list[int] = []
    k = 0
    while k < len(text):
        j = k + 1
        while j < len(text) and text[j] in digits:
            j += 1
        word += [VARIABLES.index(text[k])] * int("".join(digits[c] for c in text[k + 1:j]) or "1")
        k = j
    return tuple(word)


def parse_law_text(text: str) -> tuple[Word, Word]:
    """The law `law_text` writes, such as 1 = x² or xy = yx²."""
    u, v = text.split(" = ")
    return parse_word_text(u), parse_word_text(v)


def satisfied_classes(data: dict, table: Sequence[Sequence[int]]) -> set[str]:
    """The classes of `lattice` (`data`, as in varieties.json) whose laws the
    monoid with this table satisfies, each decided by its simplest law."""
    n = len(table)
    if not any(all(table[e][a] == a == table[a][e] for a in range(n)) for e in range(n)):
        raise ValueError("the table has no identity")
    if any(table[table[a][b]][c] != table[a][table[b][c]] for a in range(n) for b in range(n) for c in range(n)):
        raise ValueError("the table is not associative")
    evaluator = Evaluator(table)
    held = set()
    for c in data["classes"]:
        value = evaluator.holds(encoded(parse_law_text(c["law"])))
        if value is None:
            raise ValueError(f"{c['law']} has too many assignments to evaluate")
        if value:
            held.add(c["id"])
    return held


def variety_of(data: dict, classes: set[str]) -> dict:
    """The variety of `lattice` whose laws are those of these classes."""
    for v in data["varieties"]:
        if set(v["classes"]) == classes:
            return v
    raise ValueError("these laws are those of no variety listed, so the exploration is not complete")


def place(data: dict, table: Sequence[Sequence[int]]) -> dict:
    """The variety of `lattice` that the laws of the monoid with this table
    define among its laws: the smallest of them containing the variety the
    monoid generates, which may be smaller if laws beyond the order are
    needed to define it."""
    return variety_of(data, satisfied_classes(data, table))


def placements(data: dict, monoids: Sequence[tuple[str, Sequence[Sequence[int]]]], join: bool = False) -> str:
    """For each monoid, by name and table, its variety (`place`), the laws
    defining it and the number of varieties it contains; with `join`, also
    for the monoids together, the variety their product gives."""
    held = [satisfied_classes(data, table) for _, table in monoids]

    def line(name: str, classes: set[str]) -> str:
        v = variety_of(data, classes)
        below = sum(1 for w in data["varieties"] if set(v["classes"]) <= set(w["classes"]))
        return (f"{name}: {v['id']}, defined by {', '.join(v['laws'])} ({v['family']}); "
                f"{below} of the {len(data['varieties'])} varieties lie in it, itself included")

    lines = [line(f"{name} ({len(table)} elements)", classes) for (name, table), classes in zip(monoids, held)]
    if join:
        lines.append(line(f"together ({', '.join(name for name, _ in monoids)})", set.intersection(*held)))
    return "\n".join(lines)


def monoid_key(u: Sequence[int], v: Sequence[int]) -> tuple[Word, Word]:
    """The law u = v up to renaming and swapping sides, either side
    possibly empty; for 1 = w, the empty side first."""
    if u and v:
        return canonical(u, v)
    return (), renamed(u or v)


def encoded(law: tuple[Word, Word], left: bool = True) -> Law:
    """The monoid law as a semigroup law read in monoids: itself, or z = w z
    for 1 = w (z = z w if not `left`)."""
    return canonical(*law) if law[0] else unit_law(law[1], left)


@lru_cache(maxsize=None)
def collapses(law: tuple[Word, Word]) -> bool:
    """Whether the law, as `monoid_key` gives it, defines the trivial monoid
    by deletions alone: it is 1 = x, or sending some of its variables to 1
    gives such a law."""
    if law == ((), (0,)):
        return True
    return any(collapses(monoid_key(a, b)) for a, b in deletions(*law))


def small_groups(max_size: int, mace4: str = "mace4") -> list[Magma]:
    """The groups of at most `max_size` elements, by Mace4, up to isomorphism
    up to 7 elements (larger ones possibly several times)."""
    executable = shutil.which(mace4)
    if executable is None:
        raise FileNotFoundError(f"Mace4 executable {mace4!r} not found")
    problem = "formulas(assumptions).\n(x * y) * z = x * (y * z).\ne * x = x.\nx * e = x.\nx * i(x) = e.\nend_of_list.\n"
    found: dict[tuple, Magma] = {((0,),): Magma(1, ((0,),), name="G1-1")}
    for size in range(2, max_size + 1):
        output = VampireExpert._execute([executable, "-n", str(size), "-N", str(size), "-m", "-1"], problem, 3600, None)
        for block in output.split("interpretation(")[1:]:
            table = parse_mace4_model("interpretation(" + block)
            form = isomorphism_form(table) if size <= 7 else table
            found.setdefault(form, Magma(size, form, name=f"G{size}-{len(found) + 1}"))
    return list(found.values())


def classify(
        max_order: int,
        monoids: Sequence[Magma],
        workers: int = 8,
        time_limit: float = 10,
        second_vampire_time_limit: int = 30,
        second_mace4_time_limit: int = 30,
        log=print,
) -> dict:
    """The classes of the monoid laws of order at most `max_order`, laws
    equivalent among monoids, as `semigroup.py classes` sorts semigroup
    laws, with the provers given an identity: a law that defines the
    trivial monoid by deletions (`collapses`) is put with 1 = x at once;
    the others are evaluated on the monoids, and among those with the same
    values Vampire proves laws equivalent to a representative; a second
    pass tries the pairs of classes left undecided again, with Mace4 and
    Vampire for longer. Laws are compared as `encoded` semigroup laws, so
    that 1 = w and z = w z are one law there."""
    vampire, mace4 = shutil.which("vampire"), shutil.which("mace4")
    if vampire is None or mace4 is None:
        raise FileNotFoundError("Vampire and Mace4 are needed")
    every = monoid_laws(max_order)
    kept = [law for law in every if not collapses(monoid_key(*law))]
    log(f"{len(every)} monoid laws of order at most {max_order}, {len(every) - len(kept)} trivial by deletions")
    by_encoding: dict[Law, list] = {}
    for law in kept + [((), (0,))]:
        by_encoding.setdefault(encoded(law), []).append(law)
    distinct = sorted(by_encoding, key=sort_key)
    rows = evaluate(monoids, distinct, workers=workers)
    log(f"{len(distinct)} laws as semigroup laws, evaluated on {len(monoids)} monoids")
    status = lambda a, b: vampire_status(vampire, a, b, time_limit, identity=True)
    found, unresolved = law_classes(distinct, rows, status, workers, log)
    first = {"classes": len(found), "unresolved": len(unresolved)}
    log(f"{len(found)} classes, {len(unresolved)} pairs unresolved")

    position = {law: k for k, members in enumerate(found) for law in members}
    pairs = sorted({tuple(sorted((position[a], position[b]))) for a, b in unresolved} - {(k, k) for k in range(len(found))})
    representatives = [members[0] for members in found]
    log(f"second pass on {len(pairs)} pairs of classes")
    equivalent, models, undecided = settle(
        representatives, pairs, evaluate(monoids, representatives, workers=workers),
        lambda a, b: mace4_model(mace4, a, b, second_mace4_time_limit, identity=True),
        lambda a, b: vampire_status(vampire, a, b, second_vampire_time_limit, identity=True),
        workers, log,
    )
    found = merged(found, equivalent)
    log(f"{len(found)} classes, {len(undecided)} pairs undecided, {len(models)} models found")
    simplest = lambda law: (monoid_order(law), len(set(law[0] + law[1])), len(law_text(law)), law_text(law))
    groups = [sorted((law for encoding in members for law in by_encoding[encoding]), key=simplest)
              for members in found]
    groups.sort(key=lambda members: simplest(members[0]))
    entry = lambda law: {"law": law_text(law), "words": [list(law[0]), list(law[1])], "order": monoid_order(law)}
    return {
        "max_order": max_order,
        "laws": len(every),
        "trivial_by_deletions": len(every) - len(kept),
        "first_pass": first,
        "monoids": [magma_entry(m, name=m.name) for m in list(monoids) + models],
        "classes": [[entry(law) for law in members] for members in groups],
        "unresolved": [[law_text(by_encoding[representatives[i]][0]), law_text(by_encoding[representatives[j]][0])]
                       for i, j in undecided],
    }


def write_classes(args: argparse.Namespace) -> None:
    start = time.monotonic()
    log = lambda line: print(f"[{time.monotonic() - start:7.0f} s] {line}", flush=True)
    monoids: dict[tuple, Magma] = {}
    for path in args.monoids:
        for m in ETP.load_magmas(path):
            if m.identity() is not None:
                monoids.setdefault(m.table, m)
    for m in small_groups(args.group_size) + [heisenberg_group(p) for p in args.heisenberg]:
        monoids.setdefault(m.table, m)
    log(f"{len(monoids)} monoids")
    data = classify(args.max_order, list(monoids.values()), args.workers, args.time_limit,
                    args.second_vampire_time_limit, args.second_mace4_time_limit, log)
    args.results_dir.mkdir(parents=True, exist_ok=True)
    (args.results_dir / "classes.json").write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n")
    log(f"wrote {args.results_dir / 'classes.json'}")


def class_inputs(
        data: dict,
        previous_entries: Sequence[dict] = (),
        previous_implications: Sequence[dict] = (),
) -> tuple[list, list]:
    """The laws and the background implications of an exploration of the
    classes of `classify` (classes.json): a law of each class, closed under
    reversal for the duality symmetry, 1 = w written z = w z and its dual
    z = z w' (w' the reversal of w); for a self-dual class a law that is its
    own reversal where there is one, and otherwise two laws given as
    equivalent. The background: sending variables to 1 in any law of a
    class gives a law the class implies; and the implications of an earlier
    exploration of monoid laws (`previous_entries`, its equations file, and
    `previous_implications`, its implications.json), mapped to the classes."""
    groups = [[(tuple(m["words"][0]), tuple(m["words"][1])) for m in members] for members in data["classes"]]
    position = {law: k for k, members in enumerate(groups) for law in members}
    trivial = position[((), (0,))]

    def class_of(law: tuple[Word, Word]) -> int:
        key = monoid_key(*law)
        if key[0] == key[1]:
            return position[((0,), (0,))]
        if key in position:
            return position[key]
        if not collapses(key):
            raise ValueError(f"{law_text(key)} is in no class")
        return trivial

    reverse = lambda law: monoid_key(law[0][::-1], law[1][::-1])
    dual = [class_of(reverse(members[0])) for members in groups]
    chosen: dict[int, list[Law]] = {}
    for k, members in enumerate(groups):
        if k in chosen:
            continue
        law = members[0]
        if dual[k] != k:
            chosen[k], chosen[dual[k]] = [encoded(law)], [encoded(reverse(law), left=False)]
            continue
        palindrome = next((m for m in members if m[0] and canonical(m[0][::-1], m[1][::-1]) == m), None)
        if palindrome is not None:
            chosen[k] = [encoded(palindrome)]
        elif not law[0] and reverse(law) == law:
            chosen[k] = [encoded(law), encoded(law, left=False)]
        else:
            chosen[k] = [encoded(law), encoded(reverse(law), left=False)]
    names = {k: [text(law) for law in laws_of] for k, laws_of in chosen.items()}
    entries = [
        {"name": names[k][j], "equation": str(equation(law)), "monoid_class": k,
         "monoid": law_text(monoid_form(*groups[k][0]) if groups[k][0][0] else groups[k][0])}
        for k in sorted(chosen) for j, law in enumerate(chosen[k])
    ]
    entries.append({"id": ASSOCIATIVITY_NUMBER, "equation": str(ASSOCIATIVITY)})

    background: dict[tuple, dict] = {}

    def add(premise: Iterable, conclusion: Iterable) -> None:
        premise = sorted(set(premise), key=str)
        conclusion = sorted(set(conclusion) - set(premise), key=str)
        if conclusion:
            background.setdefault((tuple(premise), tuple(conclusion)), {"premise": premise, "conclusion": conclusion})

    for k, laws_of in names.items():
        for a in laws_of:
            add([a], [b for b in laws_of if b != a])
    for k, members in enumerate(groups):
        for law in members:
            for a, b in deletions(*law):
                add([names[k][0]], [names[class_of((a, b))][0]])
    ident = lambda entry: entry.get("id", entry.get("name"))
    previous = {ident(e): class_of(law_of(Equation.parse(e["equation"]))) for e in previous_entries}
    for implication in previous_implications:
        add([names[previous[a]][0] if a != ASSOCIATIVITY_NUMBER else ASSOCIATIVITY_NUMBER
             for a in implication["premise"]],
            [names[previous[a]][0] for a in implication["conclusion"] if a != ASSOCIATIVITY_NUMBER])
    return entries, list(background.values())


def write_class_inputs(args: argparse.Namespace) -> None:
    data = json.loads(args.classes.read_text())
    entries, background = class_inputs(
        data,
        json.loads(args.previous_equations.read_text()) if args.previous_equations else [],
        found_implications(args.previous_implications) if args.previous_implications else [],
    )
    seeds = data["monoids"]
    write = lambda kind, value: (args.directory / f"{kind}_{args.prefix}.json").write_text(
        "[\n" + ",\n".join(json.dumps(item, ensure_ascii=False) for item in value) + "\n]\n"
    )
    write("equations", entries)
    write("background", background)
    write("seeds", seeds)
    print(f"{len(entries)} laws, {len(background)} background implications, {len(seeds)} seeds")


def write_inputs(args: argparse.Namespace) -> None:
    entries, background = monoid_inputs(
        json.loads(args.semigroup_equations.read_text()),
        found_implications(args.semigroup_implications),
    )
    semigroups = [m for path in args.semigroups for m in ETP.load_magmas(path)]
    seeds = monoid_seeds(args.small_size, semigroups)
    write = lambda kind, value: (args.directory / f"{kind}_{args.prefix}.json").write_text(
        "[\n" + ",\n".join(json.dumps(item) for item in value) + "\n]\n"
    )
    write("equations", entries)
    write("background", background)
    write("seeds", [magma_entry(m, name=m.name) for m in seeds])
    print(f"{len(entries)} laws, {len(background)} background implications, {len(seeds)} seeds")


def main(argv: Sequence[str] | None = None) -> None:
    root = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = root.add_subparsers(dest="command", required=True)
    inputs = commands.add_parser("inputs", help="Write the input of an exploration of monoid laws.")
    inputs.add_argument("--semigroup-equations", type=Path, required=True, help="As equations_semigroup5.json.")
    inputs.add_argument("--semigroup-implications", type=Path, required=True, help="Its exploration's implications.json.")
    inputs.add_argument("--semigroups", type=Path, nargs="*", default=[], help="Files of semigroups (JSON).")
    inputs.add_argument("--small-size", type=int, default=5, help="Seed with the monoids up to this size.")
    inputs.add_argument("--prefix", default="monoid5")
    inputs.add_argument("--directory", type=Path, default=Path(__file__).parent)
    sorting = commands.add_parser("classes", help="Sort the monoid laws into classes.")
    sorting.add_argument("results_dir", type=Path)
    sorting.add_argument("--max-order", type=int, default=6)
    sorting.add_argument("--monoids", type=Path, nargs="*", default=[], help="Files of monoids (JSON) to evaluate on.")
    sorting.add_argument("--group-size", type=int, default=8, help="Also the groups up to this size.")
    sorting.add_argument("--heisenberg", type=int, nargs="*", default=[7], help="And the Heisenberg groups over these Z_p.")
    sorting.add_argument("--workers", type=int, default=8)
    sorting.add_argument("--time-limit", type=float, default=10, help="Seconds per Vampire proof.")
    sorting.add_argument("--second-vampire-time-limit", type=int, default=30)
    sorting.add_argument("--second-mace4-time-limit", type=int, default=30)
    from_classes = commands.add_parser("class-inputs", help="Write the input of an exploration of the classes.")
    from_classes.add_argument("classes", type=Path, help="The classes.json of monoid.py classes.")
    from_classes.add_argument("--previous-equations", type=Path, help="The equations of an earlier exploration.")
    from_classes.add_argument("--previous-implications", type=Path, help="Its implications.json.")
    from_classes.add_argument("--prefix", default="monoid6")
    from_classes.add_argument("--directory", type=Path, default=Path(__file__).parent)
    lists = commands.add_parser("class-lists", help="Add to an equations file the monoid laws each law stands for.")
    lists.add_argument("equations", type=Path)
    lists.add_argument("--classes", type=Path, help="The classes.json the equations were written from, if any.")
    groups = commands.add_parser("groups", help="Write constructed groups to seed an exploration with.")
    groups.add_argument("output", type=Path)
    groups.add_argument("--jordan", type=int, nargs="*", default=[5, 7], help="F_p^3 x| Z_p for these p.")
    shown = commands.add_parser("report", help="Write the classes and varieties of a finished exploration.")
    shown.add_argument("results", type=Path)
    shown.add_argument("--equations", type=Path, default=Path(__file__).parent / "equations_monoid5.json")
    shown.add_argument("--seeds", type=Path, default=Path(__file__).parent / "seeds_monoid5.json",
                       help="Monoids to look for single generators among.")
    shown.add_argument("--classes", type=Path, help="The classes.json the equations were written from, if any.")
    placing = commands.add_parser("place", help="Place monoids among the varieties of a finished exploration.")
    placing.add_argument("varieties", type=Path, help="The varieties.json of monoid.py report.")
    placing.add_argument("monoids", type=Path, nargs="+", help="Files of monoids (JSON, as magmas.json).")
    placing.add_argument("--join", action="store_true", help="Also place the monoids together (their product).")
    args = root.parse_args(argv)
    if args.command == "inputs":
        write_inputs(args)
    elif args.command == "classes":
        write_classes(args)
    elif args.command == "class-inputs":
        write_class_inputs(args)
    elif args.command == "class-lists":
        entries = class_lists(args.equations, args.classes)
        args.equations.write_text("[\n" + ",\n".join(json.dumps(e, ensure_ascii=False) for e in entries) + "\n]\n")
        print(f"{sum(len(e['monoid_class_laws']) for e in entries)} monoid laws listed in {args.equations}")
    elif args.command == "groups":
        found = [jordan_group(p) for p in args.jordan]
        args.output.write_text("[\n" + ",\n".join(
            json.dumps(magma_entry(m, name=m.name)) for m in found) + "\n]\n")
        print(f"wrote {', '.join(m.name for m in found)} to {args.output}")
    elif args.command == "report":
        seeds = ETP.load_magmas(args.seeds) if args.seeds else []
        data = lattice(args.results, args.equations, seeds, args.classes)
        (args.results / "varieties.md").write_text(report(data))
        (args.results / "varieties.json").write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n")
    elif args.command == "place":
        data = json.loads(args.varieties.read_text(encoding="utf-8"))
        monoids = [(m.name or f"{path.name}[{k}]", m.table)
                   for path in args.monoids for k, m in enumerate(ETP.load_magmas(path))]
        print(placements(data, monoids, args.join))


if __name__ == "__main__":
    main()
