# Equational Theories Project (ETP) — Magma Exploration

This exploration project applies Formal Concept Analysis (FCA) and Attribute Exploration to the **Equational Theories Project (ETP)**.

## Background

The **Equational Theories Project (ETP)** explores the complete landscape of implications and non-implications among equational laws on magmas (sets equipped with a single binary operation $*$).

Given a signature with binary operation $*$ and variables $x, y, z, \dots$, an equational law $L = R$ is an identity universally quantified over all occurring variables. Examples include:
- **Commutativity (Eq 43)**: $x * y = y * x$
- **Associativity (Eq 4512)**: $(x * y) * z = x * (y * z)$
- **Idempotence (Eq 3)**: $x = x * x$
- **Medial / Entropic**: $(x * y) * (z * w) = (x * z) * (y * w)$
- **Steiner Law 1 (Eq 16)**: $x * (x * y) = y$

## Features

- **AST Representation & Evaluation**: Expressive term trees (`Term`, `Var`, `Op`) and equations (`Equation`) evaluated against finite Cayley tables.
- **Duality Symmetries**: Anti-automorphism mappings $(x * y)^{\text{op}} = y^{\text{op}} * x^{\text{op}}$ integrated into `ExplorationBase` to reduce redundant expert queries by up to 50%.
- **Automated Counterexample Oracle (`MagmaExpert`)**: Checks candidate implications against a catalog of standard finite magmas (cyclic groups, projections, tournaments, boolean magmas), then searches for a counterexample Cayley table with the **Z3 SMT solver**, representing the operation as an uninterpreted function over the finite domain of each candidate size $n$.
- **Theorem-Proving Oracle (`VampireExpert`)**: Proves implications in equational logic with the Vampire theorem prover and refutes them with finite counterexamples of any size or with free magmas over the premise, which are usually infinite.
- **Unconfirmed Results**: An implication the expert could neither refute nor prove, because Z3's per-size solver budget ran out or Vampire found neither a proof nor a counterexample in its time limits, is accepted but reported `[UNCONFIRMED]` instead of being presented as verified; Vampire rejects it instead when it shows the implication false without a counterexample.
- **Simplified implications**: Simplifies the implications found for reading, with premises and conclusions cut to what the background, duality and the other implications do not give, and drops those that are then redundant.

## Quick Start

Run the exploration script:

```bash
python explorations/equational_theories/explore.py
```

The equations explored as attributes are listed in [`equations.json`](equations.json); each entry has an `equation` string and optional `name` and `id` fields, and the set must be closed under duality, unless `--no-duality` is given. `--axiom LAW...` (ETP ids or names among the equations) makes laws hold in every object: for semigroups, `--axiom 4512`, with [`equations_semigroup.json`](equations_semigroup.json): the first law of each ETP class of the 653 right-associated laws of order at most 4, the reversals of these laws, and associativity, 248 laws written by `etp.py equations.txt --max-order 4 --graph graph.json --semigroup` (preset [`configs/semigroup.toml`](configs/semigroup.toml)). For commutative semigroups, `--axiom 4512 43` with [`equations_csemigroup5.json`](equations_csemigroup5.json): the semigroup laws of order at most 5 in commutative form, of order at most 4 one for each class of laws equivalent among semigroups, written with [`background_csemigroup5.json`](background_csemigroup5.json), the theory of the order-4 semigroup exploration, and [`seeds_csemigroup5.json`](seeds_csemigroup5.json), the commutative semigroups of at most five elements and monomial semigroups of at most 32, by `semigroup.py commutative-inputs` (preset [`configs/csemigroup5.toml`](configs/csemigroup5.toml)). For semigroups of order at most 5, [`equations_semigroup5.json`](equations_semigroup5.json): one law of each of the 380 classes of the 3,284 semigroup laws of order at most 5, closed under reversal, the classes found by `semigroup.py classes` (results in `results/semigroup_order5_classes`), with [`background_semigroup5.json`](background_semigroup5.json), the theory of the order-4 semigroup exploration, and [`seeds_semigroup5.json`](seeds_semigroup5.json), the semigroups of at most four elements, those of the order-4 exploration, monomial semigroups and the Heisenberg groups over Z3 and Z5, written by `semigroup.py inputs` (preset [`configs/semigroup5.toml`](configs/semigroup5.toml)). For monoids, `--identity`: the provers get a constant that is an identity, seeded magmas without an identity are dropped, and truncated free monoids take the place of the truncated free semigroups; among monoids u = v is equivalent to uz = vz, so monoid laws are semigroup laws read in monoids, 1 = w being z = wz. [`equations_monoid5.json`](equations_monoid5.json) holds the monoid laws of order at most 5: the laws of `equations_semigroup5.json` and the laws 1 = w with w of six letters, each variable occurring at least twice; with [`background_monoid5.json`](background_monoid5.json), the theory of the order-5 semigroup exploration and the implications from sending variables to 1, and [`seeds_monoid5.json`](seeds_monoid5.json), the monoids of at most five elements, B2^1, A2^1 and S^1 of the semigroups of the order-5 exploration, written by `python -m explorations.equational_theories.monoid inputs` (preset [`configs/monoid5.toml`](configs/monoid5.toml), results in `results/monoid5`); `monoid.py report RESULTS_DIR` lists the classes and the varieties they define (`varieties.md`, `varieties.json`), and `hasse.py varieties.json -o PAGE` draws the varieties' Hasse diagram as an HTML page ([`hasse_template.html`](hasse_template.html)). Seeded magmas violating an axiom are dropped, and with associativity among the axioms laws are dual when their words, read without parentheses, are reversed. Use `--equations` to explore a different file:

```bash
python explorations/equational_theories/explore.py --equations my_equations.json
```

The per-magma-size solver budget is configurable with `--z3-timeout-ms` (default `30000`; `0` or less runs unbounded):

```bash
python explorations/equational_theories/explore.py --z3-timeout-ms 500
```

A tighter budget trades unconfirmed implications for speed rather than changing the answer: a query that runs out of time is reported `[UNCONFIRMED]` instead of being decided, so a smaller budget finishes sooner and leaves more implications unproved. Running unbounded removes the flagging entirely, at the cost of a few pathological searches at the larger magma sizes, which can dominate the running time.

The solver searches for counterexample magmas of sizes `--min-search-size` to `--max-search-size` (defaults `1` and `6`); the built-in pool of small standard magmas is checked first regardless:

```bash
python explorations/equational_theories/explore.py --min-search-size 4 --max-search-size 7
```

Progress reporting is controlled with `--report-every` (default `1`, showing every question the expert is asked; `0` or less prints nothing):

```bash
python explorations/equational_theories/explore.py --report-every 1
```

With `--expert vampire`, questions the pool does not refute go to the [Vampire](https://vprover.github.io) theorem prover (installed separately, e.g. `brew install vampire`). It tries to prove the implication on all cores (`--vampire-first-time-limit`, by default the proving time limit `--vampire-prove-time-limit`, `10` seconds; 3 are enough) and then, briefly, to find a counterexample of any size (`--vampire-quick-model-time-limit`, default `1`). `--vampire-workers N` gives it `N` cores instead of all, for this first attempt and for the searches it runs at once below. Failing both, it decides each law on its own, except those the premise implies by the background and the implications proved so far, for the free magma over the premise (`--vampire-row-time-limit` seconds per law outside the conclusion, by default the proving time limit; `0` leaves them unknown), whose elements are terms modulo the equations the premise derives: that magma, usually infinite, refutes the implication when a law of the conclusion is not derivable, and the implication is proved when every law of the conclusion is. Otherwise it searches for counterexamples again, to each law of the conclusion not proved, separately and on all cores (`--vampire-model-time-limit` seconds per law, default `10`), and so does the [Mace4](https://www.cs.unm.edu/~mccune/prover9/) model finder with `--mace4-time-limit S` (default `0`, not used; installed separately, e.g. `brew install prover9`), which sweeps the sizes: each Mace4 search is for one law at one size, a core that finishes one takes the smallest size not yet started, and the sweep gets `S` seconds in all. Each model found joins the pool and stops the searches for the laws it violates; the others go on until every law is violated or the time is up, so that the pool answers the next questions about the premise, and a law whose search ran out of time is not searched for again with that premise. With `--truncation-words W` and associativity among the axioms, the truncated free semigroups of the premise's variety, of at most `W` words ([`free_semigroup.py`](free_semigroup.py)), are tried first, for 30 seconds at most: they refute laws whose countermodels are too large for the model searches. With `--model-premise simplified`, the searches use a subset of the premise whose closure under the background and the implications proved is the premise (laws every object satisfies, such as `--axiom` laws, are kept); `both` searches both; models are checked against the full premise. With `--eprover-time-limit S` (default `0`, not used; installed separately, e.g. `brew install eprover`), the [E](https://eprover.org) prover first decides each law of the conclusion in the free magma's row, and Vampire only the laws it leaves; 2 seconds are enough. With `--prover9-time-limit S` (default `0`, not used; it comes with Mace4), [Prover9](https://www.cs.unm.edu/~mccune/prover9/) then tries to prove each law E leaves, before Vampire; only its proofs count. The row is completed with the known implications: what the laws proved imply is proved too, and a law that would imply a refuted one is refuted. The laws of the conclusion it proves are then accepted; the rest is rejected if Vampire shows the implication false (if only one law is left, the free magma over the premise refutes it instead), and accepted as `[UNCONFIRMED]` otherwise, or, with `--undecided reject`, rejected tentatively: each law of it gets a tentative object, with the premise and without the law, which steers the enumeration as an object does but is not a fact and is never completed, so that larger premises are still asked about, and the implications rejected tentatively are listed as open. A later implication (or its dual) that entails one rejected tentatively settles it at once: its tentative object is dropped. One that a later object or rejected implication shows false is settled when the exploration ends, a derived witness taking the place of its tentative object if no object refutes it already. Nothing they steered has to be asked again, so this mode never resumes. A question that, with its dual and the background and confirmed implications, contradicts an object or entails a rejected implication is known false and not asked: a law of its conclusion that fails on its own gets a witness, and laws that fail only together are asked about one at a time. Objects are completed only with background and confirmed implications. The dual of an unconfirmed implication is labelled `mapped unconfirmed`; with `--ask-unconfirmed-duals`, it is not added to the theory until the implication is confirmed, so that it does not steer the enumeration, and its question is asked in turn. When a later object or rejected implication refutes an unconfirmed implication (with its dual, if added, and the background and confirmed implications; unconfirmed implications contradicting them only together are allowed and reported, as minimal sets, with what they contradict), which has steered the enumeration since it was accepted, the exploration resumes at the question it was accepted at, keeping what was accepted before, the confirmed implications found after, and every object; the refuted implication is reported and dropped. The search sizes and solver budget above apply to the default `z3` expert only:

```bash
python explorations/equational_theories/explore.py --equations explorations/equational_theories/equations_1var_order4.json --expert vampire
```

With `--answer-cache FILE`, the Vampire expert keeps its answers across runs in a JSON Lines file, read at the start and added to as the run goes. A proof answers any later question with a larger premise and a smaller conclusion, whatever the settings. An undecided answer is given again only to the same question, with the same settings (time limits, cores, Vampire version) and the same premises for the model searches: a question asked otherwise, even equivalently, may be easier for the provers.

`import_answers.py RESULTS_DIR... --cache FILE` adds the undecided answers in the logs of earlier explorations with `--expert vampire` to such a file; the logs do not record the premises of the model searches, so these answers are given again whatever they are. `--seed-confirmed RESULTS_DIR...` accepts the confirmed implications of earlier explorations with `--expert vampire` or `completion`, all proved, as confirmed before the exploration starts, gives them to the expert as known, and adds their proofs to the run's.

With `--expert completion`, meant for one-variable laws, each question's premise is completed into a convergent rewrite system by Knuth–Bendix completion: the implication is proved if the sides of every law of its conclusion have the same normal form, and refuted otherwise by the free magma over the premise, whose row the normal forms decide completely and certify. Questions whose premise cannot be completed go to Vampire if it is installed. For the 31 one-variable laws of order at most four, completion decides every question, in minutes:

```bash
python explorations/equational_theories/explore.py --equations explorations/equational_theories/equations_1var_order4.json --expert completion
```

With `--background-order N`, implications derivable by equational reasoning are given to the exploration as background knowledge (one-variable equations only). The inference rules are multiplying both sides by the same term from the same side, substituting a term for the variable, and replacing a subterm by an equivalent one, applied through equations of at most `N` operations. `--background-premise-size K` (default `2`) bounds their premises; `0` computes the canonical basis of everything derivable instead, which is slower. `--background-transient-order M` lets a single multiplication or substitution reach equations of up to `M` operations, as long as rewriting with derived equations brings the result back within `N`:

```bash
python explorations/equational_theories/explore.py --equations explorations/equational_theories/equations_1var_order4.json --background-order 4 --background-transient-order 10
```

With `--etp-graph PATH --etp-equations PATH`, the implications between two of the explored laws that the [ETP](https://github.com/teorth/equational_theories) decided are given to the exploration as background knowledge, so that it asks only about premises of several laws. The two files are the ETP's [implication graph](https://teorth.github.io/equational_theories/implications/graph.json) and its [list of laws](https://github.com/teorth/equational_theories/blob/main/data/equations.txt), by which the explored laws are matched whatever their variables; an `id` must be the ETP's number of the law. `etp.py` writes chosen ETP laws, with their duals, as an equations file:

```bash
python explorations/equational_theories/etp.py equations.txt 3 43 4512 -o my_laws.json
python explorations/equational_theories/explore.py --equations my_laws.json --expert vampire --etp-graph graph.json --etp-equations equations.txt
```

With `--etp-refutations` as well, each implication between two of the explored laws that the ETP refutes is added to the context as an object that satisfies its premise and the laws the premise implies and violates its conclusion and the laws implying it, which covers the ETP's infinite counterexamples; refutations accounted for by the other objects are dropped, and the rest saved in `etp_refutations.json`.

With `--max-order K --graph graph.json` instead of numbers, it writes one law of each class of ETP laws of at most `K` operations that imply each other, closed under duality, each with the members of its class; [`equations_order2.json`](equations_order2.json) and [`equations_order3.json`](equations_order3.json) were written so, from the ETP data recorded in [`etp_version.json`](etp_version.json). `fetch_etp.py DIR` downloads that data into `DIR`, checking each file against its recorded checksum: `equations.txt` and `graph.json`, and the ETP's files of finite magmas in `DIR/magmas`. The fourth exploration of the laws of order at most three, for instance, was run as

```bash
python explorations/equational_theories/fetch_etp.py etp
python explorations/equational_theories/explore.py --equations explorations/equational_theories/equations_order3.json --expert vampire --vampire-row-time-limit 1 --mace4-time-limit 30 --etp-graph etp/graph.json --etp-equations etp/equations.txt --etp-refutations --ask-unconfirmed-duals --seed-context etp/magmas/*.txt
```

The simplified implications found for the laws of order at most two are proved in Lean in [`lean/`](lean/README.md). `completion.py RESULTS_DIR --equations FILE` certifies the negative entries of an exploration's free magmas, which rest on Vampire's saturation, by Knuth–Bendix completion: a terminating, confluent rewrite system that entails the premise and separates the two sides of a law shows that the premise does not imply it. Where the Knuth–Bendix order cannot orient an equation, a lexicographic path order is tried, which can (`--time-limit SECONDS` for each order); each certificate records its order. An equation whose sides have no variable in common, such as x◇(x◇x) = y◇(y◇y), gets a new constant c0, c1, …, to which both sides rewrite.

`certify.py RESULTS_DIR -o CERTIFICATES` writes certificates of the implications of an exploration, one JSON object per line (compressed if the name ends in `.xz`): for each a set of single-law implications that entails them, the strongest conclusions first, a chain of terms from one side of the conclusion to the other, each obtained from the last by rewriting one subterm with an instance of a premise law or of an earlier lemma, rebuilt from Vampire's proofs: those the exploration saved, used also for larger premises and, mirrored, for the dual implications, and new ones for the rest; with `--classes`, also certificates that each law of a class and the class's law imply each other, given the axioms. `verify.py RESULTS_DIR CERTIFICATES [--classes]` checks the result from these alone, with its own code ([`certificates.py`](certificates.py), [`verify.py`](verify.py) and `conceptual_exploration.verification`): each certificate, each object's row, recomputed, that the sets closed under the certified implications are exactly the intents of the context, and, with `--classes`, that the classes partition the semigroup laws of the order, enumerated anew. The certificates of the semigroup laws of order at most 5 are in [`results/semigroup5_truncated_seeded/certificates.jsonl.xz`](results/semigroup5_truncated_seeded/certificates.jsonl.xz):

```bash
python explorations/equational_theories/verify.py explorations/equational_theories/results/semigroup5_truncated_seeded explorations/equational_theories/results/semigroup5_truncated_seeded/certificates.jsonl.xz --classes
```

The same result is proved in Lean, in the ETP's form and against its library, in [`lean_order5/`](lean_order5/README.md).

`lean_etp.py` writes other explorations so too, of magmas (`MagmaTables.lean`, `Magmas*.lean`) as well as semigroups, each in the namespace `--module NAME`, its magmas named after it (`«NAME M1»`, each table once); `--equations-module NAME` declares the laws the ETP does not in a module that several results share, appending only those not declared yet, so that they build in one Lake project, and `--reduce` keeps only the magmas whose rows are not intersections of the rows of other magmas, free magmas without tables not counting. Free magmas are left out unless `free_magma_tables.json` gives a finite stand-in with the same row, as for [`results/csemigroup5_vampire_mace4_e`](results/csemigroup5_vampire_mace4_e); `verify.py RESULTS_DIR --lean PATH...`, given the Lean files or directories of the result and the module of its laws, takes their rows from the context with `--free-rows`. For an exploration that ended with open questions, such as one that rejected undecided implications tentatively, `--open FILE` replaces the comparison of the closure systems, in both forms: FILE lists the closed sets that no object settles, each with its open laws, and the check is that these are exactly the sets closed under the implications in which some law outside fails in no object satisfying the set, the objects read from `partial_context.cxt`, so that every implication is proved, refuted by an object or listed as open; `--free-rows` then takes the rows of the free magmas without tables from it. `etp_export.py RESULTS_DIR --etp ETP_DIR -o DATA_DIR` writes the result as data in the ETP's numbering and notation: `laws.txt`; `implications.txt` and `implications.json`, the implications simplified as in `simplified_implications.txt`, the background first, each followed by its dual, with `--certificates CERTIFICATES` an unconfirmed implication they entail counting as proved; `magmas.txt`, each table with the laws it satisfies and refutes, as in the ETP's `Facts` (`--reduce` as above); and `free_magmas.json`, with the rewrite systems `completion.py` certified them by and their termination orders. `--background-label TEXT` gives the background implications their origin, `(background: ETP)`, with `and reversal` (`and duality` among magmas) when they need the duals of the background implications; `--etp-data DIR`, the directory `fetch_etp.py` writes, marks an implication `new` when chains of the ETP's implications and their duals, through any ETP laws, do not give it from a single law of its premise or an assumed law. These three scripts, like `certify.py`, take `--equations FILE --axiom LAW...` for explorations run before `settings.toml` was saved. The order-4 semigroup exploration, for instance:

```bash
R=explorations/equational_theories/results/semigroup_vampire_mace4_e_etp_classes
python explorations/equational_theories/lean_etp.py $R $R/certificates.jsonl.xz --etp LEAN_DIR/.lake/packages/equational_theories -o LEAN_DIR --module Semigroup4 --equations-module ExplorationLaws
python explorations/equational_theories/verify.py $R --lean LEAN_DIR/Semigroup4 LEAN_DIR/ExplorationLaws.lean --etp LEAN_DIR/.lake/packages/equational_theories
python explorations/equational_theories/etp_export.py $R --etp LEAN_DIR/.lake/packages/equational_theories -o DATA_DIR --background-label ETP --etp-data etp
```

Magmas found earlier, such as the `magmas.json` of saved results, can be reused. Files of the ETP with one table per line, such as those in its `equational_theories/Generated/All4x4Tables/data`, are read as well. `--seed-magmas PATH...` adds them to the expert's pool, which is checked for a counterexample before the solver searches. `--seed-context PATH...` instead evaluates them on every equation and adds them to the context before the exploration starts, dropping those whose rows the others account for, so that no question they refute is asked. It also takes files of rows in the format of `free_magmas.json`, whose free magmas are known only on the laws listed. `--background PATH...` adds the implications of files in the format of `implications.json` to the background:

```bash
python explorations/equational_theories/explore.py --equations explorations/equational_theories/equations_1var_order4.json --seed-context explorations/equational_theories/results/1var_order4_sizes1-6/magmas.json
```

Options can also be read from a TOML file with `--config FILE`, keyed by option name without the dashes, the command line overriding it; paths are relative to the directory `explore.py` is run from, and patterns such as `etp/magmas/*.txt` are expanded. [`configs/order3.toml`](configs/order3.toml) holds the settings for the laws of order at most three:

```bash
python explorations/equational_theories/explore.py --config explorations/equational_theories/configs/order3.toml
```

Each run saves its options, with the commits of the repository and of the ETP data, as `settings.toml`, so that `--config RESULTS_DIR/settings.toml` runs it again, and its log (`exploration.log`), the implications found, each with its source (`implications.txt`, `implications.json`) together with the rejected implications, those rejected tentatively and the joint conflicts (also `joint_conflicts.json`), everything found simplified, each with its provenance: the background, simplified the same way, and the implications printed at the end, each followed by its dual, with each law written out, as words for semigroups (`simplified_implications.txt`), and its context (`magmas.json`, `free_magmas.json`, `etp_refutations.json`, `context.cxt` with the objects whose rows are complete, and `partial_context.cxt` with every object, `?` marking the equations not known to hold or fail), with the Vampire expert the proofs it found (`proofs.jsonl.xz`: Vampire's, E's and Prover9's, as they print them), to a new directory under `results/` named after the equations file and the starting time, or to `--results-dir PATH`.

Or open the interactive Jupyter notebook:

```bash
jupyter notebook explorations/equational_theories/explore.ipynb
```
