# Lean proof of the common-complement theorem for $4p^a q^b$

This repository accompanies Jiahui Liang, [*Common tiling complements for spectra of size 2 modulo 4 in cyclic groups of order $4p^a q^b$*](https://doi.org/10.5281/zenodo.25732070), 2026.

**Theorem 1.1 and the periodic-spectrum consequence are proved in Lean for the full range stated in the preprint.** Let $2<p<q$ be primes, $a,b\ge 1$, and $N=4p^a q^b$. Fix $Y\subseteq\mathbb Z_N$ with $m=|Y|\equiv 2\pmod 4$. If $Y$ has a spectral partner, then $m=2p^u q^v$ with $0\le u\le a$ and $0\le v\le b$. The proof derives the exact pure Fourier zeros and their reflection, first differences on both sides and the unique tiling $X\oplus T_Y=\mathbb Z_N$ for **every** spectral partner $X$ of that same $Y$. The complement is determined by the zeros of $Y$ alone.

[Read the finite statement](OrderFour/TheoremOne.lean) · [Read the real statement](OrderFour/PeriodicGrid.lean) · [Follow the proof by section](COVERAGE.md) · [Technical guide](PROOF.md)

## Independent statement checks and proof exports

[v2.1.0](https://github.com/LingYi-Liang/four-cyclic-checks/releases/tag/v2.1.0) adds the [reproduction guide](repro/README.md), [five separately stated goals](repro/Independent.lean), [recorded checker output](repro/results/verification.json) and downloadable proof data. The [v2.0.0 proof](https://github.com/LingYi-Liang/four-cyclic-checks/tree/v2.0.0) is unchanged. You can check the exports without building Mathlib or regenerate both sides from source.

The recorded status is **`PASS_WITH_COMPAT`**. All five goals matched and the six data checks passed. One additional Lean4Lean reader from 4.37.1 failed on both the paper export and a valid arithmetic control. The matching 4.33-series Lean4Lean separately replayed 52,159 declarations from the compiled conjunction of all five proofs. The [guide](repro/README.md#what-the-checkers-see) gives the exact diagnostic and limits of each check.

## What is proved

| Declaration | What to check |
|---|---|
| [`OrderFour.Paper.full`](OrderFour/MainTheorem.lean) | The exact general target in [Statements.lean](Statements.lean). No size range, divisibility premise or supplied decomposition. |
| [`OrderFour.Paper.fixed_spectrum`](OrderFour/MainTheorem.lean) | One explicit complement is chosen before the universal quantifier on partners. |
| [`OrderFour.Statement.theorem_one`](OrderFour/TheoremOne.lean) | A second formulation using exponential sums, remainders and integer division. [Literal](OrderFour/Literal.lean) defines the tests and [LiteralDigits](OrderFour/LiteralDigits.lean) proves agreement with the proof's CRT coordinates. |
| [`OrderFour.Statement.periodic_grid`](OrderFour/PeriodicGrid.lean) | A bounded Lebesgue-measurable set of measure one with orthogonal frequencies $m(\Gamma+\mathbb Z)$, $|\Gamma|=m$ and $\Gamma\subset N^{-1}\mathbb Z\cap[0,1)$, tiles almost everywhere by the prescribed translates. |
| [`OrderFour.Statement.realised`](OrderFour/Examples.lean) | The spectral hypotheses are inhabited at every allowed $2p^u q^v$. The example uses an interval against equally spaced frequencies. |

Indices in the code start at zero. The Fourier test uses unnormalised pairwise column orthogonality on a square matrix. All entries have modulus one. On the real line the orthogonality of the indicated frequencies suffices.

The scope is this family of groups and this class of periodic spectra. The general one-dimensional Fuglede conjecture remains outside these statements. The Lean proof uses alternative arguments in a few places, including the [direction comparison](DIRECTION.md). It checks a complete route to the conclusions. It does not certify every intermediate formulation, the illustrative examples or historical claims of the PDF.

## Proof route

1. [PartitionProcess](OrderFour/PartitionProcess.lean) produces a reversible finite sequence for each of the two signs, including restorations. [InteriorProgress](OrderFour/InteriorProgress.lean) excludes the ternary obstruction and [ReachDepth](OrderFour/ReachDepth.lean) proves that no unread depth can remain at a minimal stage.
2. [Tape](OrderFour/Tape.lean) constructs the physical marks and the ordered list of gate occurrences. [BackTape](OrderFour/BackTape.lean) reverses the same sequence. [PaintTape](OrderFour/PaintTape.lean) obtains the unfiltered programs.
3. [VisitCuts](OrderFour/VisitCuts.lean), [VisitPath](OrderFour/VisitPath.lean) and [OpeningVisits](OrderFour/OpeningVisits.lean) recover the cuts, intervening odd steps and initial trees. [CompleteDiagram](OrderFour/CompleteDiagram.lean) proves the existence of all the records previously required by the reduction.
4. [Paper](OrderFour/Paper.lean) combines the two signs. [MainTheorem](OrderFour/MainTheorem.lean) supplies the construction, obtains first differences and applies [Endpoint](OrderFour/Endpoint.lean) and the [fibre argument](OrderFour/Lift.lean).

## Reproduce the proof

Use [elan](https://github.com/leanprover/elan), Git and Python 3. Lean 4.33.1 and the Mathlib revision are pinned. From a fresh checkout run

```sh
git clone https://github.com/LingYi-Liang/four-cyclic-checks.git
cd four-cyclic-checks
lake exe cache get
python -B verify.py --replay
```

The cache download can be omitted when building Mathlib locally. The default verification builds with warnings as errors, checks the theorem inventory and its transitive axiom report, and requires a direct assignment of `OrderFour.Paper.full` to `OrderFour.Contract.Full`. The optional `--replay` adds `lake env leanchecker --fresh -v OrderFour`. It replays declarations in a fresh Lean kernel environment. This is a check within Lean.

[Audit.lean](Audit.lean) lists all 1790 public theorem declarations across 403 modules. The permitted axiom set is `propext`, `Classical.choice` and `Quot.sound`. To inspect the endpoint types directly run

```sh
lake env lean -DwarningAsError=true Statements.lean
```

For a negative control, `python -B verify.py --full OrderFour.Paper.conditional` should fail at the last type assignment. That older implication expects an extra construction argument. The default proof constructs it. The finite target used for this check was already present in [the earlier partial version](https://github.com/LingYi-Liang/four-cyclic-checks/blob/b5c43e13ba9d96aff49dfa4d59f76e6bcbe7ae45/Statements.lean).

## Correction to the original checks

The archived [v1.0.0](https://github.com/LingYi-Liang/four-cyclic-checks/tree/v1.0.0) was a collection of local checks. Its `Atoms.Model` used finite words with a child-count identity at every depth. This excluded nonempty finite populations, since a longest word contributed to its own count but to none of its children. That affected the applicability of the atom and one-type lemmas.

[Atoms](OrderFour/Atoms.lean) now uses coordinate streams. [StreamCounts](OrderFour/StreamCounts.lean) proves the all-depth identity and constructs an inhabited model. [CrossingExample](OrderFour/CrossingExample.lean) checks a nonempty crossing example. The construction in [MainTheorem](OrderFour/MainTheorem.lean) derives the required data from spectral pairs.

OpenAI Codex assisted with the mathematics, implementation and checks. Code is released under the [MIT license](LICENSE).
