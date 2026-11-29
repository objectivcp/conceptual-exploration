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
as the laws tell (see `report`).
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterable, Sequence
from itertools import combinations, product
from math import lcm
from pathlib import Path

from explorations.equational_theories.certify import found_implications
from explorations.equational_theories.magma import ETP, Magma
from explorations.equational_theories.semigroup import (
    Law,
    Word,
    canonical,
    equation,
    isomorphism_form,
    parse_law,
    VARIABLES,
    laws,
    small_semigroups,
    text,
)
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


def lattice(results: Path, equations_path: Path, seeds: Sequence[Magma] = ()) -> dict:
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
    few monoids of the context, whose product generates it."""
    entries = json.loads(equations_path.read_text())
    name = lambda entry: f"Eq{entry['id']}" if "id" in entry else entry["name"]
    taken = {member: name(entry) for entry in entries for member in entry["class"]}
    unit = {renamed(tuple(VARIABLES.index(c) for c in entry["monoid"][4:])): name(entry)
            for entry in entries if "monoid" in entry}
    max_order = max(len(u) + len(v) - 2 for u, v in map(parse_law, taken))
    objects, attributes, rows = read_context(results / "context.cxt")
    tables = object_tables(results)

    def attribute(law: tuple[Word, Word]) -> str:
        u, v = law
        if u and v:
            return taken[text(canonical(u, v))]
        w = renamed(u or v)
        if len(w) <= max_order:
            return taken[text(unit_law(w))]
        return unit.get(w, taken[text(((0,), (1,)))])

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

    def defining(c: int) -> list[int]:
        """The fewest class laws defining the variety, the simplest such;
        beyond three, an irredundant set, dropping the most complex first."""
        candidates = sorted(bits(c & ~always), key=lambda k: simplest(shown[k]))
        for count in range(1, 4):
            for chosen in combinations(candidates, count):
                if closure(sum(1 << k for k in chosen)) == c:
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
        intent = sum(1 << k for k, law in enumerate(shown) if satisfies(magma.table, law))
        single.setdefault(intent, magma.table)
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
             "table": rows_text(table)}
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
    write("seeds", [{"name": m.name, "size": m.size, "table": [list(row) for row in m.table]} for m in seeds])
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
    shown = commands.add_parser("report", help="Write the classes and varieties of a finished exploration.")
    shown.add_argument("results", type=Path)
    shown.add_argument("--equations", type=Path, default=Path(__file__).parent / "equations_monoid5.json")
    shown.add_argument("--seeds", type=Path, default=Path(__file__).parent / "seeds_monoid5.json",
                       help="Monoids to look for single generators among.")
    args = root.parse_args(argv)
    if args.command == "inputs":
        write_inputs(args)
    elif args.command == "report":
        seeds = ETP.load_magmas(args.seeds) if args.seeds else []
        data = lattice(args.results, args.equations, seeds)
        (args.results / "varieties.md").write_text(report(data))
        (args.results / "varieties.json").write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n")


if __name__ == "__main__":
    main()
