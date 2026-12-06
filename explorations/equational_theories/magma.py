"""Magma and Equational Theory domain for Formal Concept Analysis and Attribute Exploration.

Implements algebraic structures, term ASTs, equations, duality symmetries,
and expert counterexample search for exploring equational theories of magmas,
as studied in the Equational Theories Project (ETP).
"""

from __future__ import annotations

import json
import random
import re
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
from functools import lru_cache
from itertools import product
from pathlib import Path
from typing import TYPE_CHECKING, ClassVar

# Z3 is imported where the z3 expert searches with it, so that the Vampire
# expert, which never does, runs without z3-solver.
if TYPE_CHECKING:
    import z3

from conceptual_exploration.core.bitset import bits
from conceptual_exploration.core.context import PartialObject
from conceptual_exploration.core.implication import Implication
from conceptual_exploration.experts.base import Expert


class Term:
    """Abstract base class for terms in a magma signature (single binary operation `*`)."""

    def eval(self, env: dict[str, int], table: Sequence[Sequence[int]]) -> int:
        """Evaluate the term under a variable assignment and magma operation table."""
        raise NotImplementedError

    def to_z3(self, env: dict[str, int], op: z3.FuncDeclRef) -> z3.ArithRef | int:
        """Compile the term into a Z3 arithmetic expression, given a symbolic Z3
        function `op` standing for the (as yet undetermined) magma operation."""
        raise NotImplementedError

    def vars(self) -> frozenset[str]:
        """Return the set of free variables occurring in the term."""
        raise NotImplementedError

    def dual(self) -> Term:
        """Return the dual (opposite) term where (s * t)^op = (t^op * s^op)."""
        raise NotImplementedError

    def substitute(self, mapping: dict[str, Term]) -> Term:
        """Substitute variables with other terms."""
        raise NotImplementedError

    def size(self) -> int:
        """Return the number of variable and operation nodes in the AST."""
        raise NotImplementedError

    def op_count(self) -> int:
        """Return the number of binary operation nodes in the AST."""
        raise NotImplementedError

    def __lt__(self, other: Term) -> bool:
        return str(self) < str(other)

    def factors(self) -> list[str]:
        """Return the variables of the term from left to right: its word,
        which determines the term up to associativity."""
        if isinstance(self, Var):
            return [self.name]
        return self.left.factors() + self.right.factors()

    def right_associated(self) -> Term:
        """Return the right-associated term with the same word."""
        names = self.factors()
        term: Term = Var(names[-1])
        for name in reversed(names[:-1]):
            term = Op(Var(name), term)
        return term

    @staticmethod
    def parse(s: str) -> Term:
        """Parse a magma term from a string (e.g. 'x * (y * z)' or '(x * y) * (z * w)')."""
        s = s.strip()
        tokens = [t for t in re.split(r"(\s+|\*|\(|\))", s) if t and not t.isspace()]
        if not tokens:
            raise ValueError("Empty term string")

        pos = 0

        def parse_primary() -> Term:
            nonlocal pos
            if pos >= len(tokens):
                raise ValueError("Unexpected end of term expression")
            tok = tokens[pos]
            if tok == "(":
                pos += 1
                expr = parse_expr()
                if pos >= len(tokens) or tokens[pos] != ")":
                    raise ValueError(f"Expected ')' matching '(' at token {pos}")
                pos += 1
                return expr
            elif tok.isidentifier():
                pos += 1
                return Var(tok)
            else:
                raise ValueError(f"Unexpected token: '{tok}'")

        def parse_expr() -> Term:
            nonlocal pos
            left = parse_primary()
            while pos < len(tokens) and tokens[pos] == "*":
                pos += 1
                right = parse_primary()
                left = Op(left, right)
            return left

        result = parse_expr()
        if pos != len(tokens):
            raise ValueError(f"Extra trailing tokens in term: {tokens[pos:]}")
        return result


@dataclass(frozen=True, slots=True)
class Var(Term):
    """Variable term, e.g. `x`, `y`, `z`."""

    name: str

    def eval(self, env: dict[str, int], table: Sequence[Sequence[int]]) -> int:
        return env[self.name]

    def to_z3(self, env: dict[str, int], op: z3.FuncDeclRef) -> z3.ArithRef | int:
        return env[self.name]

    def vars(self) -> frozenset[str]:
        return frozenset([self.name])

    def dual(self) -> Term:
        return self

    def substitute(self, mapping: dict[str, Term]) -> Term:
        return mapping.get(self.name, self)

    def size(self) -> int:
        return 1

    def op_count(self) -> int:
        return 0

    def __str__(self) -> str:
        return self.name

    def __repr__(self) -> str:
        return self.name


@dataclass(frozen=True, slots=True)
class Op(Term):
    """Binary magma operation node `(left * right)`."""

    left: Term
    right: Term

    def eval(self, env: dict[str, int], table: Sequence[Sequence[int]]) -> int:
        l_val = self.left.eval(env, table)
        r_val = self.right.eval(env, table)
        return table[l_val][r_val]

    def to_z3(self, env: dict[str, int], op: z3.FuncDeclRef) -> z3.ArithRef | int:
        return op(self.left.to_z3(env, op), self.right.to_z3(env, op))

    def vars(self) -> frozenset[str]:
        return self.left.vars() | self.right.vars()

    def dual(self) -> Term:
        return Op(self.right.dual(), self.left.dual())

    def substitute(self, mapping: dict[str, Term]) -> Term:
        return Op(self.left.substitute(mapping), self.right.substitute(mapping))

    def size(self) -> int:
        return 1 + self.left.size() + self.right.size()

    def op_count(self) -> int:
        return 1 + self.left.op_count() + self.right.op_count()

    def __str__(self) -> str:
        return f"({self.left} * {self.right})"

    def __repr__(self) -> str:
        return f"({self.left} * {self.right})"


@dataclass(frozen=True, slots=True)
class Equation:
    """An equational law `LHS = RHS` on magmas, universally quantified over all occurring variables."""

    lhs: Term
    rhs: Term
    name: str | None = None
    id: int | None = None

    @property
    def variables(self) -> tuple[str, ...]:
        return tuple(sorted(self.lhs.vars() | self.rhs.vars()))

    def dual(self) -> Equation:
        """Return the dual equation under the anti-automorphism of the binary operation."""
        dual_name = f"Dual({self.name})" if self.name else None
        return Equation(self.lhs.dual(), self.rhs.dual(), name=dual_name)

    # Assignments tried at random first, and the most evaluated at once.
    SAMPLES: ClassVar[int] = 64
    BLOCK: ClassVar[int] = 2 ** 16

    def holds_in_table(self, size: int, table: Sequence[Sequence[int]]) -> bool:
        """Check if the equation holds universally in a magma defined by its Cayley table.

        Most laws that fail do so on one of a few random assignments, tried
        first. Then every assignment is tried, those of the last variables
        in blocks at once, each side evaluated to the list of its values.
        In a nilpotent magma, where every term with enough leaves is a zero,
        such a side is that zero whatever the assignment (see `_nilpotency`).
        """
        lhs: Term | int = self.lhs
        rhs: Term | int = self.rhs
        nilpotent = _nilpotency(tuple(map(tuple, table)))
        if nilpotent is not None:
            leaves, zero = nilpotent
            lhs, rhs = (zero if len(side.factors()) >= leaves else side for side in (lhs, rhs))
            if lhs == rhs == zero:
                return True
        vars_list = tuple(sorted(set().union(*(side.vars() for side in (lhs, rhs) if isinstance(side, Term)))))
        if not vars_list:
            return _values(lhs, {}, table) == _values(rhs, {}, table)

        if size ** len(vars_list) > 4 * self.SAMPLES:
            sample = random.Random(0)
            for _ in range(self.SAMPLES):
                env = {v: sample.randrange(size) for v in vars_list}
                if _values(lhs, env, table) != _values(rhs, env, table):
                    return False
        blocked = len(vars_list)
        while blocked > 1 and size ** blocked > self.BLOCK:
            blocked -= 1
        fixed, block = vars_list[:-blocked], vars_list[-blocked:]
        total = size ** blocked
        columns = {v: [i // size ** (blocked - 1 - k) % size for i in range(total)] for k, v in enumerate(block)}
        for vals in product(range(size), repeat=len(fixed)):
            env = {**columns, **dict(zip(fixed, vals))}
            left, right = _values(lhs, env, table), _values(rhs, env, table)
            if isinstance(left, int):
                left, right = right, left
            if left != right if isinstance(right, list) else any(v != right for v in left):
                return False
        return True

    def holds_in_magma(self, magma: Magma) -> bool:
        """Check if the equation holds in the given Magma."""
        return self.holds_in_table(magma.size, magma.table)

    def substitute(self, mapping: dict[str, Term]) -> Equation:
        return Equation(self.lhs.substitute(mapping), self.rhs.substitute(mapping))

    def is_equivalent_to(self, other: Equation) -> bool:
        """Check if two equations are equivalent under variable renaming and LHS/RHS swap."""
        from itertools import permutations

        vars1 = self.variables
        vars2 = other.variables
        if len(vars1) != len(vars2):
            return False

        for p in permutations(vars2):
            env = {v1: Var(v2) for v1, v2 in zip(vars1, p)}
            s_lhs = self.lhs.substitute(env)
            s_rhs = self.rhs.substitute(env)
            if (s_lhs == other.lhs and s_rhs == other.rhs) or (s_lhs == other.rhs and s_rhs == other.lhs):
                return True
        return False

    @staticmethod
    def parse(s: str, name: str | None = None, id: int | None = None) -> Equation:
        """Parse an equation string like 'x * y = y * x' or '(x * y) * z = x * (y * z)'."""
        if "=" not in s:
            raise ValueError(f"Equation string must contain '=': {s}")
        parts = s.split("=", 1)
        lhs = Term.parse(parts[0])
        rhs = Term.parse(parts[1])
        return Equation(lhs, rhs, name=name, id=id)

    def __str__(self) -> str:
        if self.name and self.id is not None:
            return f"Eq{self.id} ({self.name}): {self.lhs} = {self.rhs}"
        if self.name:
            return f"{self.name}: {self.lhs} = {self.rhs}"
        if self.id is not None:
            return f"Eq{self.id}: {self.lhs} = {self.rhs}"
        return f"{self.lhs} = {self.rhs}"

    def __repr__(self) -> str:
        return self.__str__()

    def __lt__(self, other: Equation) -> bool:
        if not isinstance(other, Equation):
            return NotImplemented
        s_id = self.id if self.id is not None else -1
        o_id = other.id if other.id is not None else -1
        if s_id != o_id:
            return s_id < o_id
        return str(self) < str(other)


def _values(term: Term | int, env: dict[str, int | list[int]], table: Sequence[Sequence[int]]) -> int | list[int]:
    """The values of a term over a block of assignments: a list, or a number
    if its variables are fixed in the block or it is a number itself."""
    if isinstance(term, int):
        return term
    if isinstance(term, Var):
        return env[term.name]
    left, right = _values(term.left, env, table), _values(term.right, env, table)
    if isinstance(left, int):
        row = table[left]
        return row[right] if isinstance(right, int) else [row[b] for b in right]
    if isinstance(right, int):
        return [table[a][right] for a in left]
    return [table[a][b] for a, b in zip(left, right)]


@lru_cache(maxsize=1024)
def _nilpotency(table: tuple[tuple[int, ...], ...], max_leaves: int = 12) -> tuple[int, int] | None:
    """(k, z) if z is a zero (z * a = a * z = z for all a) and every term with
    at least k leaves, k at most `max_leaves`, takes the value z whatever
    its variables; None otherwise.

    The values of the terms with n leaves are the products of those with i
    and n - i leaves. If they are all z for every n from k to 2k - 2, they
    are for any n >= k: a term with more leaves has a subterm with between k
    and 2k - 2 of them (descend into the bigger factor), which is z, and z
    absorbs whatever it is multiplied with.
    """
    n = len(table)
    zeros = [z for z in range(n) if all(table[z][a] == z == table[a][z] for a in range(n))]
    if not zeros:
        return None
    zero = {zeros[0]}
    values = [set(), set(range(n))]
    for leaves in range(2, 2 * max_leaves - 1):
        values.append({table[a][b] for i in range(1, leaves) for a in values[i] for b in values[leaves - i]})
        k = next((m for m in range(1, leaves + 1) if values[m] == zero), None)
        if k is not None and leaves >= 2 * k - 2 and all(values[m] == zero for m in range(k, 2 * k - 1)):
            return k, zeros[0]
    return None


@dataclass(frozen=True, slots=True)
class Magma:
    """A finite Magma (set {0, 1, ..., size-1} with a binary operation table)."""

    size: int
    table: tuple[tuple[int, ...], ...]
    name: str = ""
    # How the magma is built, if it is too large to store as a table (see
    # constructions.py); it does not take part in comparisons.
    construction: dict | None = field(default=None, compare=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.table) != self.size:
            raise ValueError(f"Table row count {len(self.table)} != size {self.size}")
        for row in self.table:
            if len(row) != self.size:
                raise ValueError(f"Table column count {len(row)} != size {self.size}")
            for v in row:
                if not (0 <= v < self.size):
                    raise ValueError(f"Table element {v} out of range [0, {self.size-1}]")

    def op(self, a: int, b: int) -> int:
        return self.table[a][b]

    def dual(self) -> Magma:
        """Return the opposite magma (transpose of the Cayley table)."""
        transposed = tuple(
            tuple(self.table[c][r] for c in range(self.size))
            for r in range(self.size)
        )
        name = f"Dual({self.name})" if self.name else ""
        construction = None
        if self.construction is not None:
            construction = {**self.construction, "dual": not self.construction.get("dual", False)}
        return Magma(self.size, transposed, name, construction)

    def identity(self) -> int | None:
        """The identity element, e with e * a = a * e = a for all a, or None."""
        return next(
            (e for e in range(self.size) if all(self.table[e][a] == a == self.table[a][e] for a in range(self.size))),
            None,
        )

    def with_identity(self) -> Magma:
        """The magma with a new identity element adjoined, numbered last: S^1."""
        n = self.size
        table = tuple(row + (a,) for a, row in enumerate(self.table)) + (tuple(range(n + 1)),)
        return Magma(n + 1, table, name=f"{self.name}^1" if self.name else "")

    def holds(self, equation: Equation) -> bool:
        """Return True if the magma satisfies the given equation universally."""
        return equation.holds_in_table(self.size, self.table)

    def evaluate_all(self, equations: Iterable[Equation]) -> tuple[set[Equation], set[Equation]]:
        """Evaluate a collection of equations, returning (positive_set, negative_set)."""
        positive: set[Equation] = set()
        negative: set[Equation] = set()
        for eq in equations:
            if self.holds(eq):
                positive.add(eq)
            else:
                negative.add(eq)
        return positive, negative

    @classmethod
    def trivial(cls) -> Magma:
        """The 1-element trivial magma."""
        return cls(1, ((0,),), name="Trivial (1-element)")

    @classmethod
    def left_projection(cls, n: int) -> Magma:
        """Left projection magma on n elements: x * y = x."""
        table = tuple(tuple(r for _ in range(n)) for r in range(n))
        return cls(n, table, name=f"Left-Projection({n})")

    @classmethod
    def right_projection(cls, n: int) -> Magma:
        """Right projection magma on n elements: x * y = y."""
        table = tuple(tuple(c for c in range(n)) for _ in range(n))
        return cls(n, table, name=f"Right-Projection({n})")

    @classmethod
    def constant(cls, n: int, c: int = 0) -> Magma:
        """Constant magma on n elements: x * y = c."""
        table = tuple(tuple(c for _ in range(n)) for _ in range(n))
        return cls(n, table, name=f"Constant({n}, c={c})")

    @classmethod
    def cyclic_addition(cls, n: int) -> Magma:
        """Cyclic group addition magma (Z_n, +): x * y = (x + y) mod n."""
        table = tuple(tuple((r + c) % n for c in range(n)) for r in range(n))
        return cls(n, table, name=f"Z_{n}(+)")

    @classmethod
    def cyclic_subtraction(cls, n: int) -> Magma:
        """Cyclic subtraction magma (Z_n, -): x * y = (x - y) mod n."""
        table = tuple(tuple((r - c) % n for c in range(n)) for r in range(n))
        return cls(n, table, name=f"Z_{n}(-)")

    @classmethod
    def cyclic_multiplication(cls, n: int) -> Magma:
        """Cyclic multiplication magma (Z_n, *): x * y = (x * y) mod n."""
        table = tuple(tuple((r * c) % n for c in range(n)) for r in range(n))
        return cls(n, table, name=f"Z_{n}(*)")

    @classmethod
    def nand(cls) -> Magma:
        """2-element NAND magma: x * y = not (x and y)."""
        table = ((1, 1), (1, 0))
        return cls(2, table, name="NAND")

    @classmethod
    def nor(cls) -> Magma:
        """2-element NOR magma: x * y = not (x or y)."""
        table = ((1, 0), (0, 0))
        return cls(2, table, name="NOR")

    @classmethod
    def implication(cls) -> Magma:
        """2-element Implication magma: x * y = (x -> y)."""
        table = ((1, 1), (0, 1))
        return cls(2, table, name="Implication (x -> y)")

    @classmethod
    def rock_paper_scissors(cls) -> Magma:
        """3-element Rock-Paper-Scissors tournament magma."""
        # 0: Rock, 1: Paper, 2: Scissors
        table = (
            (0, 1, 0),  # R*R=R, R*P=P, R*S=R
            (1, 1, 2),  # P*R=P, P*P=P, P*S=S
            (0, 2, 2),  # S*R=R, S*P=S, S*S=S
        )
        return cls(3, table, name="Rock-Paper-Scissors (tournament)")

    def __str__(self) -> str:
        lines = [f"Magma '{self.name or 'Unnamed'}' (size {self.size}):"]
        header = "  * | " + " ".join(str(i) for i in range(self.size))
        lines.append(header)
        lines.append("  --" + "+-" + "-" * (2 * self.size))
        for r in range(self.size):
            row_str = " ".join(str(self.table[r][c]) for c in range(self.size))
            lines.append(f"  {r} | {row_str}")
        return "\n".join(lines)

    def __repr__(self) -> str:
        return f"Magma(size={self.size}, name='{self.name}')"


class MagmaExpert(Expert[Magma, Equation]):
    """Expert oracle for Equational Theories Project explorations on magmas.

    Validates hypothetical implications between equational laws.
    If an implication does not hold, searches for a counterexample finite magma
    satisfying all premise equations while violating at least one conclusion equation.

    The dynamic part of the search (beyond the cached magma pool) follows the
    finite-model-search approach used by the Equational Theories Project
    (https://github.com/teorth/equational_theories): for each candidate magma
    size, the existence of a Cayley table satisfying the premises and violating
    a conclusion is encoded as an SMT problem and handed to Z3, rather than
    enumerated by brute force. The solver tries the sizes from `min_search_size`
    to `max_search_size`; the cached pool is checked whatever the sizes of its
    magmas. As with any finite-model search, failing to find a counterexample
    in that range does not prove the implication valid, since a counterexample
    may only exist at a size outside it (or be infinite).

    If `z3_timeout_ms` is set and some size runs out of time, that size is
    neither refuted nor cleared, so `is_conclusive()` reports False and the
    exploration records the implication as UNCONFIRMED rather than CONFIRMED.
    """

    def __init__(
        self,
        attributes: Sequence[Equation] | None = None,
        max_search_size: int = 3,
        initial_magmas: Sequence[Magma] | None = None,
        z3_timeout_ms: int | None = None,
        min_search_size: int = 1,
    ) -> None:
        if not 1 <= min_search_size <= max_search_size:
            raise ValueError(
                f"Search sizes must satisfy 1 <= min_search_size <= max_search_size, "
                f"got {min_search_size} and {max_search_size}"
            )
        self.attributes = tuple(attributes) if attributes is not None else None
        self.min_search_size = min_search_size
        self.max_search_size = max_search_size
        self.z3_timeout_ms = z3_timeout_ms
        self.cached_magmas: list[Magma] = []
        self._search_inconclusive = False
        # Which equations each pooled magma satisfies, by position in
        # `cached_magmas`, as masks over the equations numbered in `_bits`:
        # those evaluated so far and those of them that hold. A large pool is
        # then scanned with integer operations, each equation being evaluated
        # on each magma at most once.
        self._bits: dict[Equation, int] = {}
        self._equations: list[Equation] = []
        self._evaluated: list[int] = []
        self._holding: list[int] = []

        # Seed pool with standard magmas
        if initial_magmas is not None:
            self.cached_magmas.extend(initial_magmas)
        else:
            self._seed_default_magmas()

    def _seed_default_magmas(self) -> None:
        """Initialize the pool with fundamental algebraic counterexample magmas."""
        seeds = [
            Magma.trivial(),
            Magma.left_projection(2),
            Magma.right_projection(2),
            Magma.constant(2, 0),
            Magma.constant(2, 1),
            Magma.cyclic_addition(2),
            Magma.cyclic_subtraction(2),
            Magma.cyclic_multiplication(2),
            Magma.nand(),
            Magma.nor(),
            Magma.implication(),
            Magma.left_projection(3),
            Magma.right_projection(3),
            Magma.constant(3, 0),
            Magma.cyclic_addition(3),
            Magma.cyclic_subtraction(3),
            Magma.cyclic_multiplication(3),
            Magma.rock_paper_scissors(),
        ]
        # Generate all 16 magmas of size 2
        for entries in product(range(2), repeat=4):
            t = ((entries[0], entries[1]), (entries[2], entries[3]))
            seeds.append(Magma(2, t, name=f"Order2-{entries}"))

        seen_tables = set()
        for m in seeds:
            key = (m.size, m.table)
            if key not in seen_tables:
                seen_tables.add(key)
                self.cached_magmas.append(m)

    def validate(
        self,
        implication: Implication[Equation],
        attributes: Iterable[Equation] | None = None,
    ) -> PartialObject[Magma, Equation] | None:
        """Validate if premise equations entail conclusion equations on all magmas.

        Returns a PartialObject counterexample if refuted, or None if valid.
        A None result should be read together with `is_conclusive()`, which is
        False when the search was cut short by a solver timeout.
        """
        eval_attrs = attributes or self.attributes
        self._search_inconclusive = False

        # 1. Fast check against cached pool of magmas
        premise = self._mask(implication.premise)
        conclusion = self._mask(implication.conclusion)
        for k, magma in enumerate(self.cached_magmas):
            if self._holding_mask(k, premise) & premise == premise:
                if conclusion & ~self._holding_mask(k, conclusion):
                    return self._build_counterexample(magma, eval_attrs, implication)

        # 2. Dynamic search for a counterexample magma of size min_search_size..max_search_size
        found = self._search_counterexample(
            implication.premise,
            implication.conclusion,
            self.max_search_size,
            self.min_search_size,
        )
        if found is not None:
            self.cached_magmas.append(found)
            return self._build_counterexample(found, eval_attrs, implication)

        return None

    def add_magmas(self, magmas: Iterable[Magma]) -> int:
        """Add magmas to the pool, skipping tables it already holds; return
        how many were added."""
        seen = {(m.size, m.table) for m in self.cached_magmas}
        added = 0
        for magma in magmas:
            key = (magma.size, magma.table)
            if key not in seen:
                seen.add(key)
                self.cached_magmas.append(magma)
                added += 1
        return added

    def _mask(self, equations: Iterable[Equation]) -> int:
        mask = 0
        for eq in equations:
            bit = self._bits.get(eq)
            if bit is None:
                bit = self._bits[eq] = 1 << len(self._equations)
                self._equations.append(eq)
            mask |= bit
        return mask

    def _holding_mask(self, k: int, mask: int) -> int:
        """The equations in `mask` that pooled magma k satisfies, evaluating
        those not evaluated on it yet."""
        while len(self._evaluated) < len(self.cached_magmas):
            self._evaluated.append(0)
            self._holding.append(0)
        missing = mask & ~self._evaluated[k]
        if missing:
            magma = self.cached_magmas[k]
            for position in bits(missing):
                if magma.holds(self._equations[position]):
                    self._holding[k] |= 1 << position
            self._evaluated[k] |= missing
        return self._holding[k] & mask

    def is_conclusive(self) -> bool:
        """False when some size in the last search ended in a Z3 timeout, so that
        finding no counterexample means "undecided" rather than "none exists"."""
        return not self._search_inconclusive

    def _build_counterexample(
        self,
        magma: Magma,
        attributes: Iterable[Equation] | None,
        implication: Implication[Equation],
    ) -> PartialObject[Magma, Equation]:
        """Construct a PartialObject with positive and negative equations."""
        if attributes is not None:
            pos, neg = magma.evaluate_all(attributes)
        else:
            pos = {eq for eq in implication.premise if magma.holds(eq)}
            neg = {eq for eq in implication.conclusion if not magma.holds(eq)}
        return PartialObject(magma, pos, neg)

    def _search_counterexample(
        self,
        premises: Iterable[Equation],
        conclusions: Iterable[Equation],
        max_size: int,
        min_size: int = 1,
    ) -> Magma | None:
        """Search for a magma of size min_size..max_size satisfying premises and violating conclusions.

        Each size is checked via `_find_table_z3`, which delegates the search over
        Cayley tables of that size to the Z3 SMT solver.
        """
        # Equations usually arrive in a frozenset, whose iteration order varies with
        # PYTHONHASHSEED. That order reaches Z3 as the order of its constraints, and
        # Z3 may answer a reordered query with a different (equally valid) model, so
        # sorting is what makes a whole exploration reproducible across runs.
        import z3

        premises_list = sorted(premises)
        conclusions_list = sorted(conclusions)

        inconclusive = False
        for size in range(min_size, max_size + 1):
            result, table = self._find_table_z3(size, premises_list, conclusions_list)
            if table is not None:
                # A counterexample is a witness, so earlier timeouts no longer matter.
                return Magma(size, table, name=f"Z3-Counterexample-Size{size}")
            if result == z3.unknown:
                inconclusive = True
        self._search_inconclusive = inconclusive
        return None

    def _find_table_z3(
        self,
        size: int,
        premises: Sequence[Equation],
        conclusions: Sequence[Equation],
    ) -> tuple[z3.CheckSatResult, tuple[tuple[int, ...], ...] | None]:
        """Use Z3 to find a Cayley table of the given size satisfying all premise
        equations while violating at least one conclusion equation.

        Returns the solver verdict alongside the table, so that `unsat` (no such
        magma of this size) stays distinguishable from `unknown` (the solver gave
        up, typically on timeout).

        The magma operation is represented as an uninterpreted Z3 function `op`
        of type Int, Int -> Int, restricted to the finite domain [0, size).
        Universally quantified equations are grounded over that domain (there
        are only `size ** len(vars)` instances), turning validity of the
        implication for this size into a plain SMT satisfiability query.
        """
        import z3

        op = z3.Function(f"magma_op_{size}", z3.IntSort(), z3.IntSort(), z3.IntSort())
        solver = z3.Solver()
        if self.z3_timeout_ms is not None:
            solver.set("timeout", self.z3_timeout_ms)

        for i, j in product(range(size), repeat=2):
            solver.add(0 <= op(i, j), op(i, j) < size)

        for eq in premises:
            vars_list = eq.variables
            for vals in product(range(size), repeat=len(vars_list)):
                env = dict(zip(vars_list, vals))
                solver.add(eq.lhs.to_z3(env, op) == eq.rhs.to_z3(env, op))

        violations = []
        for eq in conclusions:
            vars_list = eq.variables
            for vals in product(range(size), repeat=len(vars_list)):
                env = dict(zip(vars_list, vals))
                violations.append(eq.lhs.to_z3(env, op) != eq.rhs.to_z3(env, op))
        if not violations:
            return z3.unsat, None

        result = solver.check(z3.Or(*violations))
        if result != z3.sat:
            return result, None

        model = solver.model()
        return result, tuple(
            tuple(model.eval(op(i, j), model_completion=True).as_long() for j in range(size))
            for i in range(size)
        )


class ETP:
    """Catalog and utilities for the Equational Theories Project (ETP)."""

    # Curated dictionary of prominent equational laws from ETP with canonical names and IDs.
    # IDs follow the ETP catalog of laws with at most four operations; larger laws have none.
    FAMOUS_EQUATIONS: ClassVar[list[tuple[int | None, str, str]]] = [
        (1, "Trivial / Reflexivity", "x = x"),
        (2, "Singleton / Degenerate", "x = y"),
        (3, "Idempotence", "x = (x * x)"),
        (4, "Left-Absorption / Left-Zero", "x = (x * y)"),
        (5, "Right-Absorption / Right-Zero", "x = (y * x)"),
        (10, "Left-Projection-Composition", "x = (x * (y * x))"),
        (16, "Steiner Law 1", "(x * (x * y)) = y"),
        (25, "Central-Identity", "x = ((x * y) * x)"),
        (25, "Right-Projection-Composition", "x = ((x * y) * x)"),
        (26, "Steiner Law 2", "((y * x) * x) = y"),
        (43, "Commutativity", "(x * y) = (y * x)"),
        (168, "Central-Groupoid", "((x * y) * (y * z)) = y"),
        (323, "Left-Idempotent-Composition", "(x * y) = (x * (x * y))"),
        (378, "Right-Idempotent-Composition", "((y * x) * x) = (y * x)"),
        (4396, "Left-Alternative", "((x * x) * y) = (x * (x * y))"),
        (4435, "Flexible", "((x * y) * x) = (x * (y * x))"),
        (4473, "Right-Alternative", "((y * x) * x) = (y * (x * x))"),
        (4512, "Associativity", "((x * y) * z) = (x * (y * z))"),
        (None, "Left-Distributive", "(x * (y * z)) = ((x * y) * (x * z))"),
        (None, "Right-Distributive", "((x * y) * z) = ((x * z) * (y * z))"),
        (None, "Self-Distributive", "((x * y) * (x * z)) = ((x * (y * z)))"),
        (None, "Medial / Entropic", "((x * y) * (z * w)) = ((x * z) * (y * w))"),
    ]

    @classmethod
    def get_famous_equations(cls) -> list[Equation]:
        """Return the list of famous equational laws from ETP."""
        return [
            Equation.parse(eq_str, name=name, id=eq_id)
            for eq_id, name, eq_str in cls.FAMOUS_EQUATIONS
        ]

    @staticmethod
    def load_equations(path: str | Path) -> list[Equation]:
        """Load equations from a JSON file.

        The file holds a list of objects with an "equation" string and
        optional "name" and "id" fields.
        """
        entries = json.loads(Path(path).read_text(encoding="utf-8"))
        return [
            Equation.parse(entry["equation"], name=entry.get("name"), id=entry.get("id"))
            for entry in entries
        ]

    @staticmethod
    def load_magmas(path: str | Path) -> list[Magma]:
        """Load magmas from a JSON file, such as the magmas.json an
        exploration's results are saved with.

        The file holds a list of objects with a "table" (a list of rows), an
        optional "size" (the number of rows) and an optional "name".
        """
        from explorations.equational_theories.constructions import build

        entries = json.loads(Path(path).read_text(encoding="utf-8"))
        return [
            build(entry["construction"], entry.get("name")) if "table" not in entry else Magma(
                entry.get("size", len(entry["table"])),
                tuple(tuple(row) for row in entry["table"]),
                name=entry.get("name", ""),
            )
            for entry in entries
        ]

    @classmethod
    def get_equation(cls, eq_id: int) -> Equation:
        """Lookup an equation by its ETP ID."""
        for eid, name, eq_str in cls.FAMOUS_EQUATIONS:
            if eid == eq_id:
                return Equation.parse(eq_str, name=name, id=eid)
        raise KeyError(f"Equation with ETP ID {eq_id} not found in catalog")

    @classmethod
    def generate_terms(cls, variables: Sequence[str], max_ops: int) -> list[Term]:
        """Generate all distinct magma terms over given variables up to max_ops binary operations."""
        vars_terms = [Var(v) for v in variables]
        by_ops: dict[int, list[Term]] = {0: vars_terms}

        for op_n in range(1, max_ops + 1):
            by_ops[op_n] = []
            for left_ops in range(op_n):
                right_ops = op_n - 1 - left_ops
                for left in by_ops[left_ops]:
                    for right in by_ops[right_ops]:
                        by_ops[op_n].append(Op(left, right))

        all_terms = []
        for op_n in range(max_ops + 1):
            all_terms.extend(by_ops[op_n])
        return all_terms

    @classmethod
    def generate_equations(
        cls,
        variables: Sequence[str] = ("x", "y", "z"),
        max_ops: int = 2,
    ) -> list[Equation]:
        """Generate all non-trivial equations between terms of at most max_ops operations."""
        terms = cls.generate_terms(variables, max_ops)
        equations: list[Equation] = []
        seen = set()

        for i, t1 in enumerate(terms):
            for t2 in terms[i:]:
                if t1 == t2:
                    continue  # Skip trivial x = x
                eq = Equation(t1, t2)
                # Keep unique up to commutative equality
                key = (t1, t2)
                if key not in seen:
                    seen.add(key)
                    equations.append(eq)
        return equations

    @staticmethod
    def get_duality_mapping(
        attributes: Sequence[Equation],
        associative: bool = False,
    ) -> Callable[[Equation], Equation]:
        """Return a duality symmetry mapping for ExplorationBase.

        Maps each equation E to its dual E^op (if present in the attribute set).
        With `associative`, for objects that are all semigroups, laws are
        compared up to associativity, as words: the dual of a law is then the
        law with both words reversed.
        Raises ValueError if attributes are not closed under duality.
        """
        def form(eq: Equation) -> Equation:
            return Equation(eq.lhs.right_associated(), eq.rhs.right_associated()) if associative else eq

        def words(eq: Equation) -> tuple:
            # The pair of words up to renaming and swapping sides.
            forms = []
            for a, b in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
                names: dict[str, int] = {}
                forms.append(tuple(tuple(names.setdefault(v, len(names)) for v in side.factors()) for side in (a, b)))
            return min(forms)

        # Among semigroups, laws are equal up to renaming exactly when their
        # words are, which a dictionary finds at once.
        by_words: dict[tuple, Equation] = {}
        if associative:
            for candidate in attributes:
                by_words.setdefault(words(candidate), candidate)
        eq_map: dict[Equation, Equation] = {}
        for eq in attributes:
            dual_eq = form(eq.dual())
            # Find matching dual in attributes using equivalence
            matched = by_words.get(words(dual_eq)) if associative else None
            for candidate in [] if associative else attributes:
                if dual_eq.is_equivalent_to(form(candidate)):
                    matched = candidate
                    break
            if matched is None:
                raise ValueError(
                    f"Attribute set is not closed under duality: no dual counterpart found for {eq}. "
                    f"Use ETP.close_under_duality(attributes) to complete the set."
                )
            eq_map[eq] = matched

        def mapping(eq: Equation) -> Equation:
            return eq_map[eq]

        return mapping

    @classmethod
    def close_under_duality(cls, equations: Iterable[Equation]) -> list[Equation]:
        """Ensure a collection of equations is closed under duality."""
        res = list(equations)
        for eq in list(equations):
            dual_eq = eq.dual()
            if not any(dual_eq.is_equivalent_to(existing) for existing in res):
                res.append(dual_eq)
        return res
