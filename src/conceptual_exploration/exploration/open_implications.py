"""What an exploration leaves open.

An implication with a single attribute as conclusion is open when it neither
follows from the proved implications nor is refuted by a known object. Its
premise can be taken closed under the proved implications. `OpenImplications`
finds all such premises with their open attributes and, among the open
implications, two short lists:

- the relative basis: with the proved implications it entails every open
  implication, so proving it proves all. When every object is known on all
  attributes, it is the canonical basis of the objects relative to the proved
  implications.
- the weakest: every open implication entails one of them, so refuting each
  of them refutes all. A -> b is one of them exactly when A is a maximal
  closed set without b. A counterexample to it has exactly the attributes A,
  so the weakest open implications stand for the meet-irreducible closed sets
  that are not known to be the intent of an object. Every closed set is an
  intersection of meet-irreducible ones, which is why these are enough.

The two are not defined alike, because proofs combine and refutations do not:
an implication can follow from several others only together, but one that
entails that some of several others holds entails one of them. So the basis
need not consist of the strongest implications, those that no other open
implication entails: a member may be entailed by a single other implication,
which in turn follows from the basis as a whole.

An implication can be in both lists or in neither. Proving all of the basis
settles everything, and so does refuting all of the weakest. Deciding every
implication of both lists, some one way and some the other, need not: between
a refuted implication of the basis and a proved weakest one, others can stay
open. The lists are then to be computed again.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from typing import Generic, TypeVar

from ..core.bitset import AttributeIndex, bits
from ..core.context import PartialObject
from ..core.implication import Implication
from ..core.theory import ImplicationTheory
from .base import ExplorationBase, ObjectConflict

A = TypeVar("A")
O = TypeVar("O")


@dataclass(frozen=True, slots=True)
class OpenPremise(Generic[A]):
    """A closed premise with its open attributes.

    `premise` is a minimal set with the closure `closure`, and `conclusion`
    an irredundant part of the open attributes `open` that with the premise
    entails all of them. `in_basis` says that premise -> conclusion belongs to
    the relative basis. `weakest` holds the attributes b for
    which premise -> b is among the weakest; these are equivalent given the
    premise, so one of them is enough. `orbit` is the position in the list of
    the first image of this premise under the symmetries, its own if that is
    itself."""

    premise: frozenset[A]
    closure: frozenset[A]
    open: frozenset[A]
    conclusion: frozenset[A]
    in_basis: bool
    weakest: frozenset[A]
    orbit: int


class OpenImplications(Generic[O, A]):
    """The open implications given proved implications and known objects.

    `symmetries` are permutations of the attributes, given as functions, that
    preserve the domain; the implications and the objects are taken with all
    their images, under compositions too. An object may be known on some
    attributes only, and is completed as far as the implications allow; one
    that contradicts them raises ObjectConflict.

    `closed_sets` is the number of sets closed under the proved
    implications. All of them are listed once, by NextClosure, so this is for
    explorations with thousands of closed sets rather than millions.
    """

    def __init__(
            self,
            attributes: Iterable[A],
            implications: Iterable[Implication[A]],
            objects: Iterable[PartialObject[O, A]] = (),
            symmetries: Iterable[Callable[[A], A]] = (),
    ) -> None:
        self.attributes = tuple(attributes)
        self._index = AttributeIndex[A](self.attributes)
        self._full = (1 << len(self.attributes)) - 1
        self._permutations = [self._permutation(symmetry) for symmetry in symmetries]
        self._theory = ImplicationTheory[A](index=self._index)
        seen = set()
        for implication in implications:
            masks = self._encode(implication.premise), self._encode(implication.conclusion)
            if masks not in seen:
                for premise, conclusion in self._orbit(masks):
                    seen.add((premise, conclusion))
                    self._theory.add(Implication(self._index.decode(premise), self._index.decode(conclusion)))
        # The closure of each attribute.
        self._single = [self._theory.closure_mask(1 << i) for i in range(len(self.attributes))]
        # The objects, by number, having each attribute and lacking it.
        self._rows: set[tuple[int, int]] = set()
        self._having = [0] * len(self.attributes)
        self._lacking = [0] * len(self.attributes)
        for obj in objects:
            self._store(obj)
        self.closed_sets = 0
        self._open: dict[int, int] = {}  # by closed premise
        self._find()
        self._premises: list[OpenPremise[A]] | None = None

    @classmethod
    def of(cls, base: ExplorationBase[O, A]) -> OpenImplications:
        """What the exploration with the given base left open: its trusted
        implications and its objects, without the tentative ones. Mappings
        that do not permute the attributes, such as identifications of
        variables, have been applied to both and are not symmetries."""
        attributes = set(base.attributes)
        return cls(
            base.attributes,
            base.trusted_implications,
            [obj for version, obj in base.context.objects.items() if version not in base.tentative_objects],
            [mapping for mapping in base.mappings if {mapping(a) for a in base.attributes} == attributes],
        )

    @property
    def premises(self) -> list[OpenPremise[A]]:
        """The premises with open attributes, smaller closures first."""
        if self._premises is None:
            self._premises = self._describe()
        return self._premises

    def count(self, up_to_symmetry: bool = False) -> int:
        """The number of open implications with a closed premise and a single
        attribute as conclusion."""
        if not up_to_symmetry:
            return sum(attributes.bit_count() for attributes in self._open.values())
        count, seen = 0, set()
        for premise, attributes in self._open.items():
            for position in bits(attributes):
                if (premise, 1 << position) not in seen:
                    seen.update(self._orbit((premise, 1 << position)))
                    count += 1
        return count

    def refuted_by(self, obj: PartialObject[O, A]) -> list[Implication[A]]:
        """The open implications that an object and its images refute, those
        with the same premise put together."""
        rows = self._orbit(self._row(obj))
        found = []
        for premise, attributes in self._open.items():
            lacked = 0
            for has, lacks in rows:
                if premise & ~has == 0:
                    lacked |= lacks
            if attributes & lacked:
                found.append(Implication(self._index.decode(premise), self._index.decode(attributes & lacked)))
        return found

    def add(self, obj: PartialObject[O, A]) -> None:
        """Take an object and its images into account."""
        for has, lacks in self._store(obj):
            for premise in [p for p in self._open if p & ~has == 0]:
                self._open[premise] &= ~lacks
                if not self._open[premise]:
                    del self._open[premise]
        self._premises = None

    # Attributes and symmetries.

    def _encode(self, attributes: Iterable[A]) -> int:
        attributes = set(attributes)
        unknown = attributes - self._index.positions.keys()
        if unknown:
            raise ValueError(f"Not among the attributes: {', '.join(sorted(map(str, unknown)))}")
        return self._index.encode(attributes)

    def _permutation(self, symmetry: Callable[[A], A]) -> list[int]:
        images = [symmetry(a) for a in self.attributes]
        if set(images) != set(self.attributes):
            raise ValueError("A symmetry must permute the attributes")
        return [self._index.positions[a] for a in images]

    def _orbit(self, masks: tuple[int, ...]) -> list[tuple[int, ...]]:
        """A tuple of sets and its images under the symmetries and their
        compositions, itself first."""
        orbit = {masks: None}
        waiting = [masks]
        while waiting:
            current = waiting.pop()
            for permutation in self._permutations:
                image = tuple(sum(1 << permutation[i] for i in bits(mask)) for mask in current)
                if image not in orbit:
                    orbit[image] = None
                    waiting.append(image)
        return list(orbit)

    # Objects.

    def _row(self, obj: PartialObject[O, A]) -> tuple[int, int]:
        """The attributes an object has and those it lacks, as far as the
        implications tell."""
        has, lacks = self._theory.closure_mask(self._encode(obj.positive)), self._encode(obj.negative)
        if has & lacks:
            raise ObjectConflict(obj.object, self._index.decode(has & lacks))
        for i in bits(self._full & ~has & ~lacks):
            if self._theory.closure_mask(has | self._single[i], avoid=lacks) & lacks:
                lacks |= 1 << i
        return has, lacks

    def _store(self, obj: PartialObject[O, A]) -> list[tuple[int, int]]:
        rows = [row for row in self._orbit(self._row(obj)) if row not in self._rows]
        for has, lacks in rows:
            number = 1 << len(self._rows)
            self._rows.add((has, lacks))
            for i in bits(has):
                self._having[i] |= number
            for i in bits(lacks):
                self._lacking[i] |= number
        return rows

    def _unrefuted(self, mask: int) -> int:
        """The attributes that no object having those of `mask` lacks. They
        include the closure of `mask`, which every such object has."""
        extent = (1 << len(self._rows)) - 1
        for i in bits(mask):
            extent &= self._having[i]
        if not extent:
            return self._full
        return self._full & ~sum(1 << i for i, lacking in enumerate(self._lacking) if extent & lacking)

    def _closure(self, mask: int, avoid: int = 0) -> int:
        """The closure of a set, or some set meeting `avoid` if that does."""
        for i in bits(mask):
            mask |= self._single[i]
        if mask & avoid:
            return mask
        return self._theory.closure_mask(mask, self._unrefuted(mask), avoid)

    # The lists.

    def _find(self) -> None:
        """NextClosure under the proved implications. A candidate is given up
        as soon as it gains an attribute before the one that gave it."""
        closed = self._theory.closure_mask(0)
        while True:
            self.closed_sets += 1
            remaining = self._unrefuted(closed) & ~closed
            if remaining:
                self._open[closed] = remaining
            for i in range(len(self.attributes) - 1, -1, -1):
                bit = 1 << i
                if closed & bit:
                    continue
                before = (bit - 1) & ~closed
                if self._single[i] & before:
                    continue
                candidate = self._closure(closed & (bit - 1) | bit, before)
                if not candidate & before:
                    closed = candidate
                    break
            else:
                return

    def _describe(self) -> list[OpenPremise[A]]:
        ordered = sorted(self._open, key=lambda mask: (mask.bit_count(), tuple(bits(mask))))
        position = {mask: k for k, mask in enumerate(ordered)}
        # The premises that are closed under the implications of the basis
        # with smaller premises.
        basis: dict[int, None] = {}
        for mask in ordered:
            if all(other & ~mask or self._open[other] & ~mask == 0 for other in basis):
                basis[mask] = None
        described: dict[int, OpenPremise[A]] = {}
        for k, mask in enumerate(ordered):
            if mask in described:
                continue
            parts = (mask, self._minimal(mask), self._irredundant(mask), self._in_all_larger(mask))
            for image, premise, conclusion, weakest in self._orbit(parts):
                if image not in described:
                    described[image] = OpenPremise(
                        premise=frozenset(self._index.decode(premise)),
                        closure=frozenset(self._index.decode(image)),
                        open=frozenset(self._index.decode(self._open[image])),
                        conclusion=frozenset(self._index.decode(conclusion)),
                        in_basis=image in basis,
                        weakest=frozenset(self._index.decode(weakest)),
                        orbit=k,
                    )
        return sorted(described.values(), key=lambda p: position[self._index.encode(p.closure)])

    def _minimal(self, closed: int) -> int:
        """A minimal set with the given closure."""
        kept = closed
        for i in bits(closed):
            if self._closure(kept & ~(1 << i)) >> i & 1:
                kept &= ~(1 << i)
        return kept

    def _irredundant(self, closed: int) -> int:
        """Open attributes of a closed set that with it entail the others,
        none of them entailed by the rest. Those entailing least are left
        out first."""
        attributes = kept = self._open[closed]
        for i in sorted(bits(attributes), key=lambda i: (self._single[i].bit_count(), -i)):
            if attributes & ~self._closure(closed | kept & ~(1 << i)) == 0:
                kept &= ~(1 << i)
        return kept

    def _in_all_larger(self, closed: int) -> int:
        """The attributes that all closed sets larger than a closed set have
        and it lacks. If this set has open attributes and is meet-irreducible,
        they are all open: an object having it and lacking one of them has no
        other attribute."""
        common = self._full & ~closed
        for i in bits(self._full & ~closed):
            common &= self._closure(closed | 1 << i)
            if not common:
                break
        return common
