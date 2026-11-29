"""Magmas described by a construction instead of a table, for groups too
large to store: a magma's entry in a JSON file of magmas (seeds, an
exploration's magmas.json) may give

    "construction": {"kind": "jordan", "p": 7}

instead of "table", and `build` makes the table; with "dual": true, the
dual (transposed) table. The kinds:

- "heisenberg": the Heisenberg group over Z_p, the upper unitriangular 3 x 3
  matrices, of p^3 elements;
- "jordan": the semidirect product of F_p^3 by Z_p, the generator acting by a
  unipotent Jordan block, of p^4 elements.
"""

from __future__ import annotations

from collections.abc import Iterable

from explorations.equational_theories.magma import Magma


def heisenberg_group(p: int) -> Magma:
    """The Heisenberg group over Z_p, the upper unitriangular 3 x 3 matrices,
    of p^3 elements: for an odd prime p, a non-abelian group of exponent p,
    the smallest there is. It satisfies x = y^p x but not xy = yx, which no
    model search of p^3 = 125 elements finds for p = 5."""
    elements = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    index = {e: k for k, e in enumerate(elements)}
    times = lambda u, v: ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2] + u[0] * v[1]) % p)
    table = tuple(tuple(index[times(u, v)] for v in elements) for u in elements)
    return Magma(len(elements), table, name=f"Heisenberg group over Z{p}", construction={"kind": "heisenberg", "p": p})


def jordan_group(p: int) -> Magma:
    """The semidirect product of F_p^3 by Z_p, the generator acting by a
    unipotent Jordan block: a group of p^4 elements and nilpotency class 3,
    of exponent p for p >= 5. In a group, x y^2 x = y x^2 y says that xy and
    yx commute, the 2-Engel law, which by Levi forces class at most 2 when
    there are no elements of order 3: so this group satisfies x = y^p x but
    not x y^2 x = y x^2 y, and no group of exponent p with fewer elements
    does."""
    def act(s: int, v: tuple) -> tuple:
        a, b, c = v
        return (a + s * b + s * (s - 1) // 2 * c) % p, (b + s * c) % p, c % p

    elements = [((a, b, c), t) for a in range(p) for b in range(p) for c in range(p) for t in range(p)]
    index = {e: k for k, e in enumerate(elements)}
    times = lambda g, h: (tuple((x + y) % p for x, y in zip(g[0], act(g[1], h[0]))), (g[1] + h[1]) % p)
    table = tuple(tuple(index[times(g, h)] for h in elements) for g in elements)
    return Magma(len(elements), table, name=f"F{p}^3 x| Z{p}, Jordan block", construction={"kind": "jordan", "p": p})


KINDS = {"heisenberg": heisenberg_group, "jordan": jordan_group}


def build(construction: dict, name: str | None = None) -> Magma:
    """The magma of a construction, named `name` if given."""
    magma = KINDS[construction["kind"]](construction["p"])
    if construction.get("dual"):
        magma = magma.dual()
    return Magma(magma.size, magma.table, name=name or magma.name, construction=dict(construction))


def entry(magma: Magma, **fields) -> dict:
    """The magma as an entry of a JSON file of magmas: its construction if it
    has one, its table otherwise, with `fields` (name, found_as, ...)."""
    described = {"construction": magma.construction} if magma.construction else {"table": [list(r) for r in magma.table]}
    return {**fields, "size": magma.size, **described}


def compact(entries: Iterable[dict]) -> list[dict]:
    """The entries with the table of each constructed group, recognized by
    its name (or the name it was found as) and checked equal to the built
    one, replaced by its construction."""
    names = {_name(kind, p): {"kind": kind, "p": p} for kind in KINDS for p in (3, 5, 7, 11)}
    result = []
    for e in entries:
        construction = names.get(e.get("found_as") or e.get("name"))
        if construction is not None and "table" in e:
            if e.get("dual_of"):
                construction = {**construction, "dual": True}
            if tuple(map(tuple, e["table"])) != build(construction).table:
                raise ValueError(f"{e.get('name')} is not the table of {construction}")
            e = {k: v for k, v in e.items() if k != "table"} | {"construction": construction}
        result.append(e)
    return result


def _name(kind: str, p: int) -> str:
    return f"Heisenberg group over Z{p}" if kind == "heisenberg" else f"F{p}^3 x| Z{p}, Jordan block"
