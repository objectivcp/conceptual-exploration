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

to write equations_monoid5.json, background_monoid5.json and seeds_monoid5.json.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterable, Sequence
from itertools import combinations, product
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
    small_semigroups,
    text,
)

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
    args = root.parse_args(argv)
    if args.command == "inputs":
        write_inputs(args)


if __name__ == "__main__":
    main()
