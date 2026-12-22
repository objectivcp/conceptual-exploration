"""Unit tests for the Magma and Equational Theories Project (ETP) exploration domain."""

import subprocess
import sys
from pathlib import Path

import pytest

from conceptual_exploration import AttributeExploration, Implication
from conceptual_exploration.exploration.base import ExplorationBase
from explorations.equational_theories.magma import ETP, Equation, Magma, MagmaExpert, Op, Term, Var


def test_term_parsing_and_eval():
    t1 = Term.parse("x")
    assert isinstance(t1, Var)
    assert t1.name == "x"
    assert t1.vars() == {"x"}

    t2 = Term.parse("x * y")
    assert isinstance(t2, Op)
    assert t2.left == Var("x")
    assert t2.right == Var("y")
    assert t2.vars() == {"x", "y"}

    t3 = Term.parse("((x * y) * z)")
    assert isinstance(t3, Op)
    assert t3.vars() == {"x", "y", "z"}
    assert t3.size() == 5
    assert t3.op_count() == 2

    # Evaluation on a simple 2-element magma (Z2 addition: 0+1=1, 1+1=0)
    z2 = Magma.cyclic_addition(2)
    env = {"x": 1, "y": 1, "z": 0}
    # ((1 + 1) + 0) = 0 + 0 = 0
    assert t3.eval(env, z2.table) == 0


def test_term_duality():
    t = Term.parse("(x * y) * z")
    dual_t = t.dual()
    assert str(dual_t) == "(z * (y * x))"


def test_a_term_is_right_associated_by_its_word():
    t = Term.parse("((x * y) * x) * z")
    assert t.factors() == ["x", "y", "x", "z"]
    assert str(t.right_associated()) == "(x * (y * (x * z)))"


def test_in_semigroups_the_dual_of_a_law_reverses_its_words():
    # The dual of x = y(x(yy)) is ((yy)x)y = x, which only up to
    # associativity is x = y(y(xy)).
    eq66 = Equation.parse("x = y * (x * (y * y))", id=66)
    eq73 = Equation.parse("x = y * (y * (x * y))", id=73)
    with pytest.raises(ValueError, match="not closed under duality"):
        ETP.get_duality_mapping([eq66, eq73])
    dual = ETP.get_duality_mapping([eq66, eq73], associative=True)
    assert dual(eq66) == eq73 and dual(eq73) == eq66
    with pytest.raises(ValueError, match="not closed under duality"):
        ETP.get_duality_mapping([eq66], associative=True)


def test_equation_parsing_and_holds():
    comm = Equation.parse("x * y = y * x", name="Commutativity")
    assoc = Equation.parse("(x * y) * z = x * (y * z)", name="Associativity")
    idem = Equation.parse("x * x = x", name="Idempotence")

    # Trivial magma satisfies all equations
    trivial = Magma.trivial()
    assert comm.holds_in_magma(trivial)
    assert assoc.holds_in_magma(trivial)
    assert idem.holds_in_magma(trivial)

    # Z_2(+) is commutative and associative, but not idempotent (1+1=0 != 1)
    z2_add = Magma.cyclic_addition(2)
    assert comm.holds_in_magma(z2_add)
    assert assoc.holds_in_magma(z2_add)
    assert not idem.holds_in_magma(z2_add)

    # Z_2(-) is not associative: (0-1)-1 = 1-1 = 0, but 0-(1-1) = 0-0 = 0... wait in Z2 + and - are the same!
    # Let's test Z_3(-): (0 - 1) - 1 = 2 - 1 = 1 mod 3. 0 - (1 - 1) = 0 - 0 = 0 != 1
    z3_sub = Magma.cyclic_subtraction(3)
    assert not assoc.holds_in_magma(z3_sub)
    assert not comm.holds_in_magma(z3_sub)

    # Left projection (x * y = x) is associative, idempotent, but not commutative for n >= 2
    left_proj = Magma.left_projection(2)
    assert assoc.holds_in_magma(left_proj)
    assert idem.holds_in_magma(left_proj)
    assert not comm.holds_in_magma(left_proj)


def test_magma_duality():
    # Left projection opposite is right projection
    lp = Magma.left_projection(3)
    rp = lp.dual()
    assert rp.table == Magma.right_projection(3).table

    left_abs = Equation.parse("x * y = x", name="Left-Absorption")
    right_abs = Equation.parse("y * x = x", name="Right-Absorption")

    assert lp.holds(left_abs)
    assert not lp.holds(right_abs)
    assert rp.holds(right_abs)
    assert not rp.holds(left_abs)


def test_magma_expert_counterexample():
    comm = Equation.parse("x * y = y * x", name="Commutativity")
    assoc = Equation.parse("(x * y) * z = x * (y * z)", name="Associativity")

    expert = MagmaExpert([comm, assoc], max_search_size=3)
    # Question: Does Commutativity imply Associativity?
    impl = Implication(frozenset([comm]), frozenset([assoc]))
    counterexample = expert.validate(impl)
    assert counterexample is not None
    assert comm in counterexample.positive
    assert assoc in counterexample.negative


def test_magma_expert_finding_no_counterexample_is_inconclusive():
    comm = Equation.parse("x * y = y * x", name="Commutativity")
    assoc = Equation.parse("(x * y) * z = x * (y * z)", name="Associativity")
    impl = Implication(frozenset([comm]), frozenset([assoc]))

    # No magma of one element refutes the implication, but one of three does:
    # a bounded search that finds nothing proves nothing.
    expert = MagmaExpert([comm, assoc], max_search_size=1, initial_magmas=[])
    assert expert.validate(impl) is None
    assert not expert.is_conclusive()

    # The verdict is per call, so a counterexample clears the earlier one.
    expert.max_search_size = 3
    counterexample = expert.validate(impl)
    assert counterexample is not None
    assert counterexample.refutes(impl)
    assert expert.is_conclusive()

    # So does one from the pool.
    assert expert.validate(Implication([assoc], [comm])) is not None
    assert expert.validate(Implication([comm, assoc], [comm])) is None
    assert not expert.is_conclusive()
    assert expert.validate(impl) is not None
    assert expert.is_conclusive()


def test_counterexample_search_respects_size_range():
    comm = Equation.parse("x * y = y * x", name="Commutativity")
    assoc = Equation.parse("(x * y) * z = x * (y * z)", name="Associativity")
    impl = Implication(frozenset([comm]), frozenset([assoc]))

    sizes = []
    expert = MagmaExpert([comm, assoc], min_search_size=2, max_search_size=4, initial_magmas=[])
    expert._find_table_z3 = lambda size, premises, conclusions: sizes.append(size)
    assert expert.validate(impl) is None
    assert sizes == [2, 3, 4]

    with pytest.raises(ValueError):
        MagmaExpert(min_search_size=4, max_search_size=3)
    with pytest.raises(ValueError):
        MagmaExpert(min_search_size=0)


def test_counterexample_search_sorts_equations():
    """Equations must reach Z3 in a stable order, or runs stop being reproducible.

    Premises and conclusions normally arrive as frozensets, whose iteration order
    varies with PYTHONHASHSEED; Z3 can answer a reordered query with a different
    (equally valid) model, which sends the whole exploration down another path.
    """
    seen = []
    expert = MagmaExpert(max_search_size=3, initial_magmas=[])

    def record(size, premises, conclusions):
        seen.append((list(premises), list(conclusions)))

    expert._find_table_z3 = record
    expert._search_counterexample(
        frozenset([ETP.get_equation(43), ETP.get_equation(4512), ETP.get_equation(3)]),
        frozenset([Equation.parse("(x * y) * (z * w) = (x * z) * (y * w)"), ETP.get_equation(4435)]),
        3,
    )

    assert seen, "expected the search to consult the solver"
    for premises, conclusions in seen:
        assert premises == sorted(premises)
        assert conclusions == sorted(conclusions)


def test_inconclusive_expert_accepts_as_unconfirmed():
    from conceptual_exploration.experts.base import Expert
    from conceptual_exploration.exploration.base import ImplicationSource

    eq_idem = Equation.parse("x = x * x", name="Idempotence", id=3)
    eq_left_zero = Equation.parse("x = x * y", name="Left-Zero", id=4)
    attributes = [eq_left_zero, eq_idem]

    class UndecidedExpert(Expert[Magma, Equation]):
        """Never refutes anything, and never manages to decide either."""

        def validate(self, implication, attributes=None):
            return None

        def is_conclusive(self) -> bool:
            return False

    base = ExplorationBase[Magma, Equation](attributes=attributes)
    AttributeExploration(base, UndecidedExpert()).run()

    assert base.unconfirmed_implications
    for impl in base.unconfirmed_implications:
        assert base.implication_sources[impl] is ImplicationSource.UNCONFIRMED
        # Unconfirmed implications are still accepted, not silently dropped.
        assert impl in base.accepted_implications

    # The search for small counterexamples confirms nothing either.
    base = ExplorationBase[Magma, Equation](attributes=attributes)
    AttributeExploration(base, MagmaExpert(attributes=attributes, max_search_size=3)).run()
    assert base.accepted_implications
    assert set(base.unconfirmed_implications) == set(base.accepted_implications)

    # An expert is conclusive unless it says otherwise, which means confirmed.
    class SureExpert(UndecidedExpert):
        def is_conclusive(self) -> bool:
            return Expert.is_conclusive(self)

    base = ExplorationBase[Magma, Equation](attributes=attributes)
    AttributeExploration(base, SureExpert()).run()
    assert base.accepted_implications and not base.unconfirmed_implications


def test_etp_catalog():
    famous = ETP.get_famous_equations()
    assert len(famous) >= 15
    eq_comm = ETP.get_equation(43)
    assert "Commutativity" in (eq_comm.name or "")
    eq_assoc = ETP.get_equation(4512)
    assert "Associativity" in (eq_assoc.name or "")


def test_magma_attribute_exploration():
    # Explore a set of ETP equations
    eq_singleton = Equation.parse("x = y", name="Singleton", id=2)
    eq_idem = Equation.parse("x = x * x", name="Idempotence", id=3)
    eq_left_zero = Equation.parse("x = x * y", name="Left-Zero", id=4)
    eq_right_zero = Equation.parse("x = y * x", name="Right-Zero", id=5)
    eq_comm = Equation.parse("x * y = y * x", name="Commutativity", id=43)

    attributes = [eq_singleton, eq_idem, eq_left_zero, eq_right_zero, eq_comm]
    duality_map = ETP.get_duality_mapping(attributes)

    base = ExplorationBase[Magma, Equation](
        attributes=attributes,
        mappings=[duality_map],
    )
    expert = MagmaExpert(attributes=attributes, max_search_size=3)
    exploration = AttributeExploration(base, expert, evaluate_all=True)

    state = exploration.run()
    assert state.questions_asked > 0
    assert len(base.accepted_implications) > 0

    # Singleton (x = y) should imply all other equations
    singleton_impls = [
        impl for impl in base.accepted_implications
        if eq_singleton in impl.premise
    ]
    assert len(singleton_impls) > 0

    # Left-Zero (x = x * y) implies Idempotence (x = x * x)
    assert base.implications.entails(
        Implication(frozenset([eq_left_zero]), frozenset([eq_idem]))
    )
    # Right-Zero (x = y * x) implies Idempotence (x = x * x)
    assert base.implications.entails(
        Implication(frozenset([eq_right_zero]), frozenset([eq_idem]))
    )


if __name__ == "__main__":
    test_term_parsing_and_eval()
    test_term_duality()
    test_equation_parsing_and_holds()
    test_magma_duality()
    test_magma_expert_counterexample()
    test_magma_expert_finding_no_counterexample_is_inconclusive()
    test_counterexample_search_sorts_equations()
    test_inconclusive_expert_accepts_as_unconfirmed()
    test_etp_catalog()
    test_magma_attribute_exploration()
    print("All Magma ETP tests passed successfully!")


def test_expert_pool_can_be_seeded_from_a_file(tmp_path):
    import json

    path = tmp_path / "magmas.json"
    path.write_text(json.dumps([
        {"name": "M1", "size": 2, "table": [[0, 0], [1, 1]]},
        {"name": "M2", "size": 3, "table": [[1, 2, 0], [2, 0, 1], [0, 1, 2]]},
    ]))
    magmas = ETP.load_magmas(path)
    assert [m.size for m in magmas] == [2, 3]
    assert magmas[1].table == ((1, 2, 0), (2, 0, 1), (0, 1, 2))

    expert = MagmaExpert(initial_magmas=[], max_search_size=1)
    assert expert.add_magmas(magmas) == 2
    assert expert.add_magmas(magmas) == 0  # tables already pooled are skipped

    # Only the size-3 magma is commutative and not idempotent, and only the pool can
    # refute the implication, since the solver searches size 1 only.
    commutative = Equation.parse("x * y = y * x")
    idempotent = Equation.parse("x = x * x")
    counterexample = expert.validate(Implication({commutative}, {idempotent}))
    assert counterexample is not None
    assert counterexample.object.table == magmas[1].table


def test_the_runner_imports_without_z3():
    # Only the z3 expert searches with Z3, so the runner, and with it the
    # Vampire expert, must not need z3-solver.
    code = "import sys; sys.modules['z3'] = None; import explorations.equational_theories.explore"
    subprocess.run([sys.executable, "-c", code], cwd=Path(__file__).resolve().parent.parent, check=True)
