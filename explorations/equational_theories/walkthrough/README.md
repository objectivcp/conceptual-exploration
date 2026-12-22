# Exploring your own laws

From a list of laws to every implication between their conjunctions: what is proved, what is refuted, what is open, and how to settle the rest. The example is seven laws around distributivity, in [`laws.json`](laws.json). Replace it with your own file.

## Install

```bash
git clone https://github.com/objectivcp/conceptual-exploration.git
cd conceptual-exploration
pip install -e .
```

The proofs come from the [Vampire](https://vprover.github.io) theorem prover, installed separately (`brew install vampire`, or a release from its site). Run the commands below from the repository root.

## 1. Write the laws

```json
[
  {"name": "idempotent", "equation": "x = x * x"},
  {"name": "commutative", "equation": "x * y = y * x"},
  {"name": "left distributive", "equation": "x * (y * z) = (x * y) * (x * z)"},
  {"name": "right distributive", "equation": "(x * y) * z = (x * z) * (y * z)"},
  {"name": "medial", "equation": "(x * y) * (z * w) = (x * z) * (y * w)"},
  {"name": "left involutory", "equation": "x = y * (y * x)"},
  {"name": "right involutory", "equation": "x = (x * y) * y"}
]
```

- The operation is `*` (write it for the ETP's `◇`). The laws hold for all values of their variables.
- With each law, list its dual, the law read from right to left, unless it is equivalent to the law itself. Each question then answers its dual too. Otherwise, give `--no-duality` in step 2.
- To use the ETP's numbers, give `"id": 43` instead of, or besides, a name.

## 2. Explore

```bash
python explorations/equational_theories/explore.py --equations explorations/equational_theories/walkthrough/laws.json --expert vampire --undecided reject --vampire-prove-time-limit 5 --vampire-model-time-limit 5 --results-dir results/first
```

This takes a few minutes. The exploration asks 25 questions, such as whether left and right distributivity together imply mediality. Vampire proves the implication or finds a countermodel, which also answers every later question it refutes. With `--undecided reject`, a question that it can do neither for is set aside as open and the exploration goes on. Longer time limits leave less open.

`results/first/simplified_implications.txt` has the implications found. There are five, and their duals:

```
[1] left involutory, right involutory  =>  commutative
[2] right distributive, left involutory  =>  idempotent
[3] commutative, right involutory  =>  left involutory
[4] commutative, right distributive  =>  left distributive
[5] idempotent, medial  =>  right distributive
```

(The file also writes out each law.)

## 3. See what is open

```bash
python explorations/equational_theories/open_implications.py results/first
```

```
Open: 7 implications (6 up to duality) with a single law as conclusion, with 7 premises (6 up to duality).
Theories: between 36 and 43.

The weakest open implications (1). Refuting each of them, with its dual, refutes every open implication:
  right distributive ∧ left involutory ∧ right involutory  =>  medial   (premise 6)

The open premises (6), each with a conclusion that entails all its open laws. Those marked † (1) are the relative basis: proving them proves every open implication:
  1. † left distributive ∧ right distributive  =>  medial   (1 open law)
  2. idempotent ∧ left distributive ∧ right distributive  =>  medial   (1 open law)
  3. commutative ∧ right distributive  =>  medial   (1 open law)
  4. idempotent ∧ commutative ∧ right distributive  =>  medial   (1 open law)
  5. left distributive ∧ right distributive ∧ left involutory  =>  medial   (1 open law)
  6. right distributive ∧ left involutory ∧ right involutory  =>  medial   (1 open law)
```

(Shortened: the command writes out each law.) A theory is a set of these laws that is exactly what some magma satisfies.

There are two ways to finish:

- **Prove the relative basis** (†), here the implication with the smallest premise. Everything open then follows.
- **Refute the weakest**, here the implication with the largest premise. A countermodel refutes everything open.

If some are proved and others refuted, implications between them can stay open. Go through steps 4 and 5 and list again.

## 4. Settle it

One magma is needed: distributive on both sides, involutory on both sides, and not medial. Such a magma is a distributive quasigroup, and the smallest ones that are not medial have 81 elements ([Stanovský, Example 3.4](https://arxiv.org/abs/1505.06609)), too many for a model finder to come across. But one is known from finite geometry, a Hall triple system. [`hall81.py`](hall81.py) writes its table:

```bash
python explorations/equational_theories/walkthrough/hall81.py
python explorations/equational_theories/open_implications.py results/first --add hall81.json
```

```
hall81.json: 1 magma
  Hall triple system (size 81): refutes 7 open implications, such as right distributive, left involutory, right involutory => medial

Together, with their opposites, they refute 7 open implications of 7 and settle 7 premises of 7.

Nothing is open: every implication follows from the proved ones or is refuted by a known magma.
Theories: 43.
```

The laws are checked on the table, so it does not matter where a magma comes from. The file is a JSON list of magmas, each with a `table`, or a text file with one table such as `[[0, 1], [1, 0]]` a line.

Without such an idea, raise the time limits, add other tools (`--mace4-time-limit`, `--eprover-time-limit`, `--prover9-time-limit`), or pass the weakest open implications on to someone who may have one.

## 5. Continue with what is known

```bash
python explorations/equational_theories/explore.py --equations explorations/equational_theories/walkthrough/laws.json --expert vampire --undecided reject --seed-confirmed results/first --seed-context results/first/magmas.json hall81.json --results-dir results/final
```

The proved implications and the magmas are taken over, so only what they leave undecided is asked again: here nothing, and it takes a second. If questions were left, they would be put to the provers with the new limits.

## 6. Check the result

```bash
python explorations/equational_theories/certify.py results/final -o results/final/certificates.jsonl
python explorations/equational_theories/verify.py results/final results/final/certificates.jsonl
```

```
21 objects: their rows are right
9 certificates are right, 9 of them implications between the laws
The implications are a basis of the theory: 43 closed sets, the intents of the context
```

`certify.py` turns Vampire's proofs into chains of rewriting steps. `verify.py` checks these steps, evaluates each law on each magma, and checks that no implication is missing, without using the code of the exploration.

So `results/final` answers every question of the form "do these laws imply that one?" for the seven laws: 43 of their 128 sets are theories.

## Other laws

- **More laws.** The number of theories matters more than the number of laws: thousands are fine, millions are not. The 149 laws of order at most 3 give at most 3,867, the 388 semigroup laws of order at most 5 give 4,450.
- **Semigroups and other classes.** Laws that every magma should satisfy are listed with the others and given to `--axiom`: `--axiom 4512` with associativity as the law with the `id` 4512. For monoids, add `--identity`.
- **What the ETP knows.** For laws with ETP numbers, its implications can be given as background and its magmas as countermodels: see [`configs/order3.toml`](../configs/order3.toml).
- **Lean.** `lean_etp.py` writes a checked result for the ETP's Lean project.

[`../README.md`](../README.md) describes all options.
