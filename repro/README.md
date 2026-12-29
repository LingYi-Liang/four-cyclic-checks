# Reproducing the five checks

The [v2.1.0 release](https://github.com/LingYi-Liang/four-cyclic-checks/releases/tag/v2.1.0) adds reproducibility tools and data for the [v2.0.0 proof](https://github.com/LingYi-Liang/four-cyclic-checks/tree/2d5dbe34ade9e8462ccdfa33c89eedff004acfa0). The proof sources, library version, toolchain and Mathlib pin are unchanged. These checks cover the finite theorem and the stated periodic application of the [preprint](https://doi.org/10.5281/zenodo.25732070).

* [Read the five propositions](Independent.lean) alongside the [finite](Fuglede/Targets.lean) and [real-line](Fuglede/LineTarget.lean) definitions.
* [See the five proofs](Four.lean) and the [section-by-section correspondence](../COVERAGE.md).
* [Inspect the recorded results](results/verification.json), [second run from source](results/rebuild.json), [file hashes](results/exports.json) and [proof dependencies](results/reachability.json).

## Check the released data

Use Python 3.11 or newer, Git and the official Lean 4.37.1 distribution with its checkers. The Python scripts use the standard library. These commands use [elan](https://github.com/leanprover/elan) and the [GitHub CLI](https://cli.github.com/).

```sh
git clone --branch v2.1.0 --depth 1 https://github.com/LingYi-Liang/four-cyclic-checks.git
cd four-cyclic-checks
elan toolchain install leanprover/lean4:v4.37.1
gh release download v2.1.0 -R LingYi-Liang/four-cyclic-checks -p '*.ndjson.gz' -D downloads
python -B repro/run.py replay --assets downloads
```

Alternatively, save [challenge.ndjson.gz](https://github.com/LingYi-Liang/four-cyclic-checks/releases/download/v2.1.0/challenge.ndjson.gz) and [solution.ndjson.gz](https://github.com/LingYi-Liang/four-cyclic-checks/releases/download/v2.1.0/solution.ndjson.gz) in `downloads/` by hand. The pair occupies about 90 MB compressed and 555 MB unpacked. [SHA256SUMS](https://github.com/LingYi-Liang/four-cyclic-checks/releases/download/v2.1.0/SHA256SUMS) and [license notices](https://github.com/LingYi-Liang/four-cyclic-checks/releases/download/v2.1.0/NOTICES.txt) accompany them.

The script checks the size and SHA-256 of each compressed file and each unpacked export against [exports.json](results/exports.json). It runs the six checks below without loading the paper library or Mathlib. This path needs only the `repro/` directory, the two archives, Python and the 4.37.1 tools. Success prints `DATA_CHECKS_PASSED`. It verifies the supplied pair. To tie the challenge to its source, rebuild it as described below.

## Rebuild from source

From the same checkout, keep 4.37.1 installed and add the compiler pinned by [lean-toolchain](../lean-toolchain). Building the library and fetching Mathlib require substantially more time and disk space than checking the exports.

```sh
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python -B verify.py --replay
python -B repro/run.py setup
python -B repro/run.py check
```

1. [verify.py](../verify.py) builds the library, checks its theorem inventory, axiom dependencies and endpoint types, then uses Lean's fresh kernel replay with `--replay`. Omitting this flag skips that last step.
2. `setup` fetches pinned revisions of [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) and [Lean4Lean](https://github.com/digama0/lean4lean/tree/61ff34ddcc852e9cec61a73f3e688b6b2011b78e), then builds the exporter and [replay driver](ReplayRoot.lean). The default location is `.lake/repro-tools/`. See [tools.py](tools.py) for the pins.
3. `check` builds both sides in separate directories, audits the five proofs, exports them, runs the controls and data checks, probes the extra reader and replays the compiled conjunction with the matching Lean4Lean. It does not require release downloads. Compare the sizes and SHA-256 values in `report.json` with [exports.json](results/exports.json) for a byte-level comparison. A successful local rebuild checks the newly generated data on their own merits.

For manual toolchain installations, set `ORDERFOUR_LEAN433` and `ORDERFOUR_LEAN437` to the respective **bin directories**. Keep the 4.33.1 binaries first on `PATH` for `lake` and `verify.py`. Set `ORDERFOUR_TOOLS` to override the tool build directory. The recorded run used Windows x86-64 with these bin directories set explicitly. The [second run](results/rebuild.json) rebuilt the tools in a new directory and reproduced both uncompressed exports byte for byte. Its control rows keep the raw process status. An expected rejection is marked with `"expected": true`. The two reader probe failures are discussed below.

Each command other than `setup` in [run.py](run.py) prints its output directory under `.lake/reproduction/`. Use `--work PATH` for a new or empty destination. A complete run writes `report.json`, `checks.json`, the two exports, the control results and per-check logs. An incomplete run can leave intermediate files. Check the process exit code and final status.

### Other ways to inspect the result

| Command from the repository root | Purpose |
|---|---|
| `python -B repro/run.py replay --assets downloads --rebuild-challenge` | After setup and Mathlib preparation, compile the specifications without the proof library and check the downloaded solution against them. Only the solution archive is read. |
| `python -B repro/run.py export` | Build and export both sides without checking the exported data. |
| `python -B repro/run.py controls` | Exercise the comparator on small arithmetic examples after setup. |
| `python -B repro/paths.py --to OrderFour.Direct.same_type` | Recompute the six library dependency counts after building the proof and print a shortest path from `OrderFour.Paper.full`. |
| `python -B repro/test_repro.py` | Test the Python checks and the consistency of the published records without Lean. |

## What the checkers see

[Independent.lean](Independent.lean) imports Mathlib and two short definition files. It has no import of `OrderFour`. The finite hypotheses are primes $2<p<q$, positive $a,b$, $N=4p^a q^b$ and $|Y|\equiv 2\pmod 4$. All five names have the prefix `CheckPaper.`.

| Name | Statement under review |
|---|---|
| `allConclusions` | The finite statement in exponential sums and ordinary digit tests, including size, divisibility, reflected zeros, separation and unique tiling for every partner. |
| `shared` | Fix $Y$, choose the explicit $T_Y$, then quantify over all its spectral partners. |
| `attained` | Spectral examples and tilings for every allowed size $2p^u q^v$. |
| `periodic` | The indicated grid of orthogonal frequencies gives an explicit almost-everywhere tiling for the bounded, measure-one set. |
| `limitedLine` | The implication using the complete spectrum predicate for the specific periodic class in the statement. |

[export.py](export.py) generates five deliberately unsolved declarations in the challenge directory. The proof directory contains [Four.lean](Four.lean) with complete proofs and no challenge import. The placeholders in the challenge mark exactly the obligations for the solution. The only allowed axioms in the proofs are `propext`, `Classical.choice` and `Quot.sound`. The [controls](controls.py) accept a true arithmetic example and require rejection of an added premise, a changed definition with the same name, an extra axiom and a proof using `sorry`.

| Data check | Recorded observation |
|---|---|
| [Lake comparison and axiom check](CompareExports.lean) | `MATCH 5` and `AXIOMS OK` using `Lake.Check.compareAt` and `checkAxioms`. |
| `con-leche` and `con-ron` | Both accepted 31,910 challenge declarations and 52,162 solution declarations with `--verified --compare`. Both identified all five proofs. |
| `nanoda_bin` | 54,415 declarations checked with no errors. Tools count declarations differently. |
| `leanchecker-paranoid` and `leanchecker` | Both completed `--from-export` with exit code 0. |

**Recorded full status — `PASS_WITH_COMPAT`.** The additional 4.37.1 `lean4lean --import` reader exited with code 1 on the paper export. It also failed on a correct arithmetic control built with 4.33.1, with the identical diagnostic in both cases.

```text
uncaught exception: at Nat.mod: (kernel) unknown constant 'Decidable.intro'
```

[replay.py](replay.py) preserves the failure. This compatibility status requires the same executable, matching exit codes and that exact diagnostic on both inputs. Any other failure stops the run. The matching 4.33-series Lean4Lean separately checked 52,159 declarations reachable from [the conjunction of the five proofs](Envelope.lean) in a fresh environment using compiled `.olean` inputs. It leaves the failing NDJSON reader recorded as incompatible. If both reader probes pass and every other check succeeds the status is `PASS`.

These are checks on one host with separate import paths and shared pinned dependencies. The data checks use the Lake library directly and separate checker processes. They provide neither OS sandboxing nor independent human peer review. The match between the written propositions and the intended mathematics remains open to inspection. The unrestricted one-dimensional Fuglede conjecture lies outside the five targets.
