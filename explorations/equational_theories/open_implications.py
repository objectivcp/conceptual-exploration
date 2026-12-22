"""What an exploration of laws leaves open, and what new magmas settle.

usage: open_implications.py RESULTS_DIR [--certificates FILE] [--add FILE ...] [--json FILE]
                            [--equations FILE --axiom LAW ...]

RESULTS_DIR is an exploration's output (implications.json,
partial_context.cxt and settings.toml; --equations and --axiom stand in for
the settings.toml of explorations run before it was saved). The exploration
should have had an expert that proves what it confirms (vampire or
completion); if its confirmed implications may not be proved, a note says so.
An implication
with a single law as conclusion is open when it neither follows from the
proved implications nor is refuted by a known magma. Unconfirmed and
tentatively rejected implications count as undecided. Premises are taken
closed under the proved implications, and up to duality if the exploration
used it. The command prints

- the number of open implications and of their premises, and bounds on the
  number of theories, the sets of laws of the exploration that are all those
  some magma satisfies;
- the open premises, each with an irredundant conclusion that entails all its
  open laws. Proving all those marked † (the relative basis) proves everything
  that is open. Refuting all those marked ‡ (the weakest open implications)
  refutes everything that is open. The law to refute is given where it is not
  the conclusion; a magma refuting it satisfies exactly the laws that follow
  from the premise. Each mark includes the duals.

Proving some of these and refuting others need not settle everything, even
if it decides all that are marked: run the command again with what is known
then.

--certificates FILE counts the implications of proof certificates
(certificates.py) as proved too, after checking each: implications proved
after the exploration, or elsewhere.

--add FILE takes magmas found elsewhere into account, with their opposites:
a JSON file such as magmas.json, a file with one table a line, as the ETP's,
or a JSON file of rows in the format of free_magmas.json, for magmas known on
some laws only or too large for a table. It prints which open implications
each refutes, apart from the others. A magma that violates a proved
implication is an error. The results are not changed; to continue from
them, give explore.py the file with --seed-context.

--json FILE writes the open premises, in the format that verify.py --open
checks: for each, `premise`, its `closure`, its `open` laws, `conclusion`,
whether it belongs to the relative `basis`, the laws for which it is among the
`weakest`, which are equivalent given the premise, and the position of its
`dual`, counting from 0. verify.py checks the list against the magmas of
RESULTS_DIR, so without --add.
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from collections.abc import Sequence
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if __package__ in (None, ""):
    # Run as a script: make the repository importable.
    sys.path[:0] = [str(REPO_ROOT / "src"), str(REPO_ROOT)]

from conceptual_exploration import Implication, ObjectConflict, OpenImplications, PartialContext, PartialObject
from explorations.equational_theories.certificates import CertificateError, check_certificate, parse_law
from explorations.equational_theories.etp import load_magmas
from explorations.equational_theories.explore import is_rows_file
from explorations.equational_theories.magma import ETP, Equation
from explorations.equational_theories.verify import (
    VerificationError, exploration_setting, law_key, read_certificates)

PROVED = ("background", "confirmed", "mapped")
PROVERS = ("vampire", "completion")  # the experts that confirm by proof only


class Laws:
    """The laws of an exploration, by the names its files use."""

    def __init__(self, equations: Sequence[Equation], axioms: Sequence[str]):
        self.by_name = {self.name(eq): eq for eq in equations}
        self.axioms = {name for name in self.by_name if name.removeprefix("Eq") in axioms}
        associativity = Equation.parse("x * (y * z) = (x * y) * z")
        self.associative = any(self.by_name[a].is_equivalent_to(associativity) for a in self.axioms)
        # The order the results list the laws in.
        self.names = sorted(self.by_name, key=lambda n: (self.by_name[n].id is None, self.by_name[n].id or 0))
        self._position = {name: k for k, name in enumerate(self.names)}

    @staticmethod
    def name(eq: Equation) -> str:
        return f"Eq{eq.id}" if eq.id is not None else eq.name or f"{eq.lhs} = {eq.rhs}"

    def named(self, idents: Sequence[int | str], path: Path) -> set[str]:
        names = {f"Eq{i}" if isinstance(i, int) else i for i in idents}
        if names - set(self.by_name):
            raise ValueError(f"{path}: not laws of the exploration: {', '.join(sorted(names - set(self.by_name)))}")
        return names

    def sorted(self, names) -> list[str]:
        return sorted(names, key=self._position.__getitem__)

    def idents(self, names) -> list[int | str]:
        return [name if self.by_name[name].id is None else self.by_name[name].id for name in self.sorted(names)]

    def text(self, names) -> str:
        def law(name):
            eq = self.by_name[name]
            written = f"{eq.lhs} = {eq.rhs}"
            return written if name == written else f"{name}: {written}"
        return " ∧ ".join(map(law, self.sorted(names))) or "∅"

    def dual(self):
        """The duality, as a function on names."""
        mapping = ETP.get_duality_mapping(list(self.by_name.values()), associative=self.associative)
        duals = {name: self.name(mapping(eq)) for name, eq in self.by_name.items()}
        return duals.__getitem__


def certified(path: Path, laws: Laws, identity: bool = False) -> list[Implication]:
    """The implications between the laws that the certificates of a file
    prove, each checked."""
    key = lambda law: law_key(law, laws.associative)
    by_key = {key(parse_law(f"{eq.lhs} = {eq.rhs}")): name for name, eq in laws.by_name.items()}
    # Among monoids, certificates may use the identity laws.
    assumed = {key(parse_law(law)) for law in ("1 * x = x", "x * 1 = x")} if identity else set()
    proved = []
    for certificate in read_certificates(path):
        premise, conclusion = check_certificate(certificate)
        used = {key(law) for law in premise} - assumed
        if used | {key(conclusion)} <= by_key.keys():
            proved.append(Implication({by_key[k] for k in used}, {by_key[key(conclusion)]}))
    return proved


def read_results(results: Path, equations: Path | None = None, axioms: Sequence[str] | None = None,
                 certificates: Path | None = None) -> tuple[Laws, OpenImplications, dict]:
    """The laws of an exploration, what it left open, and its settings."""
    equations_path, axiom_ids = exploration_setting(results, REPO_ROOT, equations, axioms)
    settings_path = results / "settings.toml"
    settings = tomllib.loads(settings_path.read_text(encoding="utf-8")) if settings_path.exists() else {}
    laws = Laws(ETP.load_equations(equations_path), axiom_ids)
    path = results / "implications.json"
    entries = json.loads(path.read_text(encoding="utf-8"))
    proved = [Implication(laws.named(e["premise"], path), laws.named(e["conclusion"], path))
              for e in entries if e["source"] in PROVED]
    if certificates:
        proved += certified(certificates, laws, bool(settings.get("identity")))
    context = PartialContext.from_cxt(results / "partial_context.cxt")
    laws.named(context.attributes, results / "partial_context.cxt")
    symmetries = [] if settings.get("no-duality") else [laws.dual()]
    return laws, OpenImplications(laws.names, proved, context.objects.values(), symmetries), settings


def read_magmas(path: Path, laws: Laws, identity: bool = False) -> tuple[list[PartialObject], list[str]]:
    """The magmas of a file, as rows over the laws, and the names of those
    left out: they violate an axiom or, among monoids, have no identity."""
    if is_rows_file(path):
        return [PartialObject(e.get("name", f"{path.stem}:{k}"),
                              laws.named(e["positive"], path) | laws.axioms, laws.named(e["negative"], path))
                for k, e in enumerate(json.loads(path.read_text(encoding="utf-8")), start=1)], []
    rows, left_out = [], []
    for k, magma in enumerate(load_magmas(path), start=1):
        name = f"{magma.name or f'{path.stem}:{k}'} (size {magma.size})"
        if not all(magma.holds(laws.by_name[a]) for a in laws.axioms) or identity and magma.identity() is None:
            left_out.append(name)
            continue
        positive, negative = magma.evaluate_all(laws.by_name.values())
        rows.append(PartialObject(name, set(map(laws.name, positive)), set(map(laws.name, negative))))
    return rows, left_out


def records(found: OpenImplications, laws: Laws, dual=None) -> list[dict]:
    position = {p.closure: k for k, p in enumerate(found.premises)}
    return [{"premise": laws.idents(p.premise), "closure": laws.idents(p.closure), "open": laws.idents(p.open),
             "conclusion": laws.idents(p.conclusion), "basis": p.in_basis, "weakest": laws.idents(p.weakest),
             **({"dual": position[frozenset(map(dual, p.closure))]} if dual else {})}
            for p in found.premises]


def _some(number: int, noun: str) -> str:
    return f"{number:,} {noun}{'' if number == 1 else 's'}"


def report(found: OpenImplications, laws: Laws, duality: bool) -> str:
    """The open implications, for reading, one of each pair of duals."""
    if not found.premises:
        return (f"Nothing is open: every implication follows from the proved ones or is refuted by a known magma.\n"
                f"Theories: {found.closed_sets:,}.")
    shown = [p for k, p in enumerate(found.premises) if p.orbit == k]
    up_to = lambda n: f" ({n:,} up to duality)" if duality else ""
    lines = [
        f"Open: {_some(found.count(), 'implication')}{up_to(found.count(up_to_symmetry=True))} with a single law as "
        f"conclusion, with {_some(len(found.premises), 'premise')}{up_to(len(shown))}.",
        f"Theories: between {found.closed_sets - len(found.premises):,} and {found.closed_sets:,}.",
    ]
    lines += [
        "",
        f"The open premises{', one of each pair of duals' if duality else ''}, each with a conclusion that entails all its "
        "open laws:",
        f"  † prove all of these ({sum(p.in_basis for p in shown)}), and everything open is proved",
        f"  ‡ refute all of these ({sum(bool(p.weakest) for p in shown)}), and everything open is refuted",
        "",
    ]
    for k, p in enumerate(shown, start=1):
        marks = ("†" if p.in_basis else " ") + ("‡" if p.weakest else " ")
        refute = "" if not p.weakest or p.conclusion <= p.weakest else f"; to refute: {laws.text(laws.sorted(p.weakest)[:1])}"
        lines.append(f"{k:>3}. {marks} {laws.text(p.premise)}  =>  {laws.text(p.conclusion)}   "
                     f"({_some(len(p.open), 'open law')}{refute})")
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="List the implications an exploration of laws leaves open.")
    parser.add_argument("results", type=Path, metavar="RESULTS_DIR")
    parser.add_argument("--certificates", type=Path, metavar="FILE",
                        help="proof certificates whose implications count as proved too, after a check of each")
    parser.add_argument("--add", type=Path, nargs="+", default=[], metavar="FILE",
                        help="files of magmas found elsewhere to take into account, with what each settles: tables or "
                             "rows, as for explore.py --seed-context")
    parser.add_argument("--json", type=Path, metavar="FILE",
                        help="write the open premises to FILE, in the format that verify.py --open checks")
    parser.add_argument("--equations", type=Path, metavar="FILE", help="the equations file, without a settings.toml")
    parser.add_argument("--axiom", nargs="+", metavar="LAW", help="the axioms, without a settings.toml")
    args = parser.parse_args(argv)
    try:
        laws, found, settings = read_results(args.results, args.equations, args.axiom, args.certificates)
    except ObjectConflict as conflict:
        parser.exit(1, f"The magma {conflict.object} of {args.results} violates the proved implications, on "
                       f"{', '.join(sorted(conflict.attributes))}.\n")
    except (OSError, ValueError, CertificateError, VerificationError) as error:
        parser.error(str(error))
    duality = not settings.get("no-duality")
    print(f"{args.results}: {_some(len(laws.names), 'law')}, {found.closed_sets:,} sets closed under the proved implications.")
    entries = json.loads((args.results / "implications.json").read_text(encoding="utf-8"))
    if (settings.get("expert") not in PROVERS and not settings.get("seed-confirmed")
            and any(e["source"] == "confirmed" for e in entries)):
        print("Its confirmed implications count as proved here, but "
              + ("its expert proves nothing: an earlier version called an implication confirmed when Z3 found no "
                 "counterexample of the sizes searched." if "expert" in settings else
                 "without a settings.toml it is not known whether they were."))
    if settings.get("undecided", "accept") != "reject" and found.premises:
        print("This exploration accepted undecided implications provisionally (undecided is not \"reject\" in its "
              "settings), so some open implications may never have been put to its provers.")

    if args.add:
        before, sets = found.count(), {p.closure for p in found.premises}
        added = []
        for path in args.add:
            try:
                rows, left_out = read_magmas(path, laws, bool(settings.get("identity")))
            except (OSError, ValueError) as error:
                parser.error(str(error))
            print(f"\n{path}: {_some(len(rows) + len(left_out), 'magma')}")
            if left_out:
                print(f"  left out, since they violate an axiom or have no identity: {', '.join(left_out)}")
            for row in rows:
                try:
                    refuted = found.refuted_by(row)
                except ObjectConflict as conflict:
                    parser.exit(1, f"{conflict.object} of {path} violates the proved implications: they give it "
                                   f"{laws.text(conflict.attributes)}, which it does not satisfy.\n")
                number = sum(len(i.conclusion) for i in refuted)
                example = ""
                if refuted:
                    shown = max(refuted, key=lambda i: (len(i.premise), len(i.conclusion)))
                    premise = next(p.premise for p in found.premises if p.closure == shown.premise)
                    example = (f", such as {', '.join(laws.sorted(premise)) or '∅'} => "
                               f"{laws.sorted(shown.conclusion)[0]}")
                print(f"  {row.object}: refutes {_some(number, 'open implication') if number else 'none that is open'}{example}")
            added += rows
        for row in added:
            found.add(row)
        settled = len(sets) - len(found.premises)
        print(f"\nTogether{', with their opposites,' if duality else ''} they refute "
              f"{_some(before - found.count(), 'open implication')} of {before:,} and settle {_some(settled, 'premise')} "
              f"of {len(sets):,}.")
    print("\n" + report(found, laws, duality))
    if args.json:
        entries = records(found, laws, laws.dual() if duality else None)
        args.json.write_text("[\n" + ",\n".join("  " + json.dumps(e, ensure_ascii=False) for e in entries) + "\n]\n",
                             encoding="utf-8")
        print(f"\nWrote {_some(len(entries), 'premise')} to {args.json}.")


if __name__ == "__main__":
    main()
