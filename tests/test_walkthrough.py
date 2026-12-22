"""Unit tests that keep the walkthrough for one's own laws in step with the code."""

import json
import re
import subprocess
import sys
from pathlib import Path

from conceptual_exploration import Implication, OpenImplications, PartialObject
from explorations.equational_theories.etp import load_magmas
from explorations.equational_theories.magma import ETP

REPO = Path(__file__).resolve().parent.parent
WALKTHROUGH = REPO / "explorations/equational_theories/walkthrough"
TEXT = (WALKTHROUGH / "README.md").read_text(encoding="utf-8")
DUAL = {"left distributive": "right distributive", "left involutory": "right involutory"}
DUAL |= {b: a for a, b in DUAL.items()}


def implications():
    """The five implications the walkthrough shows, with their duals."""
    found = re.findall(r"^\[\d\] (.*?)  =>  (.*)$", TEXT, re.MULTILINE)
    assert len(found) == 5
    pairs = [(premise.split(", "), [conclusion]) for premise, conclusion in found]
    return [Implication(p, c) for p, c in pairs] + [
        Implication([DUAL.get(a, a) for a in p], [DUAL.get(a, a) for a in c]) for p, c in pairs]


def test_the_laws_shown_are_those_of_the_file():
    shown = json.loads(re.search(r"```json\n(.*?)```", TEXT, re.DOTALL).group(1))
    assert shown == json.loads((WALKTHROUGH / "laws.json").read_text(encoding="utf-8"))


def test_the_magma_refutes_what_is_open(tmp_path):
    subprocess.run([sys.executable, WALKTHROUGH / "hall81.py"], cwd=tmp_path, check=True)
    laws = ETP.load_equations(WALKTHROUGH / "laws.json")
    (magma,) = load_magmas(tmp_path / "hall81.json")
    positive, negative = magma.evaluate_all(laws)
    assert (magma.size, {law.name for law in negative}) == (81, {"medial"})
    # The one weakest open implication, and the number of theories.
    premise = {"right distributive", "left involutory", "right involutory"}
    proved = OpenImplications([law.name for law in laws], implications())
    assert proved.closed_sets == 43 and "Theories: 43." in TEXT
    assert next(p.closure for p in proved.premises if p.premise <= premise and "medial" in p.weakest) == {
        law.name for law in positive}


def test_the_commands_name_existing_scripts_and_options():
    commands = re.findall(r"^python (\S+)(.*)$", TEXT, re.MULTILINE)
    assert len(commands) == 7
    for script in {script for script, _ in commands} - {"explorations/equational_theories/walkthrough/hall81.py"}:
        options = {o for s, arguments in commands if s == script for o in re.findall(r"--[a-z0-9-]+", arguments)}
        out = subprocess.run([sys.executable, REPO / script, "--help"], capture_output=True, text=True, check=True).stdout
        assert options <= set(re.findall(r"--[a-z0-9-]+", out))
