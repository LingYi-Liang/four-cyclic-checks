# Common tiling complements in cyclic groups of order $4p^a q^b$

Supplementary Lean 4 proofs for Jiahui Liang, *Common tiling complements for spectra of size 2 modulo 4 in cyclic groups of order $4p^a q^b$* (preprint, 2026).

The paper considers distinct odd primes $p,q$, positive exponents $a,b$, and a fixed spectrum $Y$ with $|Y| \equiv 2 \pmod 4$. It constructs one tiling complement for **every** spectral partner of $Y$. The Lean code checks selected steps. The full theorem and the real-line application have not been formalized.

## Reproduce the checks

Use Lean 4.33.1 through [elan](https://github.com/leanprover/elan) and Git. The toolchain and Mathlib commit are pinned in this repository. From a fresh checkout run the following commands.

```sh
git clone --branch v1.0.0 https://github.com/LingYi-Liang/four-cyclic-checks.git
cd four-cyclic-checks
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The cache download is optional if you build Mathlib locally. [Audit.lean](Audit.lean) lists the transitive axiom dependencies of all 78 public theorem declarations across 15 modules. The only axioms expected anywhere in that output are `propext`, `Classical.choice` and `Quot.sound`. Some results use fewer or none.

## Guide to the proofs

All links below point to source files. The declarations are in the `OrderFour` namespace.

| Paper | Files | Conclusion and inputs |
|---|---|---|
| Lemma 3.1 | [Roots](OrderFour/Roots.lean) | The two-root decision when both digits vary, assuming the conditional one-tree rules and separation at a double skip. |
| Lemmas 3.2–3.3 | [Grid](OrderFour/Grid.lean), [Histories](OrderFour/Histories.lean), [Intersection](OrderFour/Intersection.lean) | The integer table, conditional congruences and induction for exact prefix intersections. The input describes individual readings and conditional populations. |
| Corollary 3.5 | [Targets](OrderFour/Targets.lean) | Under common targets two paths reach a positive joint population. A disagreement on one axis would require an earlier disagreement on the other. |
| Lemma 5.2 | [Quarter](OrderFour/Quarter.lean) | The sum identities for a possible high-to-low change and integrality of the entries imply divisibility by four. |
| Lemma 6.1 and Proposition 6.3 | [Readout](OrderFour/Readout.lean), [Bridge](OrderFour/Bridge.lean) | Reduced operator relations imply the same Boolean mask under the two shears. The two cross identities rule out simultaneous changes of the low bits on a flat block. |
| Lemma 7.2 | [Halves](OrderFour/Halves.lean), [Readout](OrderFour/Readout.lean) | Independence on disjoint subtrees, agreement at the root under a varying common label, and the half-mass obstruction. |
| Proposition 7.3 | [Stops](OrderFour/Stops.lean), [Atoms](OrderFour/Atoms.lean), [Uniform](OrderFour/Uniform.lean) | A nonuniform, nonfixed stop cannot be refined. The longest two words determine an atom. Given the local stopping alternatives and target multiplicities in both orientations, the type is constant. |
| Proof of Theorem 1.1 | [Balance](OrderFour/Balance.lean) | A full set of selected digits with first-difference separation has equal child counts under each parent and a vanishing sum at the corresponding character. |
| Final tiling argument | [Digits](OrderFour/Digits.lean), [Tiling](OrderFour/Tiling.lean) | A CRT chart and fixed masks determine a common complement. Its size and unique representation follow in `ZMod (4*p^a*q^b)` from the partner size and first-difference tests. |

### The interfaces to the paper

- `Histories.Axis` records a local selection budget, the child-count identity, parent steps and the existence of one-axis conditional counts. `Histories.Samples` requires that the sum of those counts reproduce the actual population with a multiplicity coprime to the axis prime. Words are stored in reverse order, so a shorter physical prefix appears as a list suffix. To interpret the all-depth count identities, extend finite words with a fixed zero tail and put zero on empty branches.
- `Histories.Readings.intersection` computes the count at the longer word on each axis for crossing or equal-depth paths. `leftConsistent` and `rightConsistent` in [Stops](OrderFour/Stops.lean) handle nested prefixes as well. `Histories.Readings.meet` gives the common-target conclusion.
- `Bridge.Reduced` lists the relations after reduction at a prime over two. `Bridge.sameMask` uses the fact that the corresponding entry of the reduced odd matrix is nonzero.
- `Atoms.Model.present` describes a single orientation. Each low stop has an odd number of rows of low bit zero. In each high stop the low bit is fixed or the two marginals prevent further reading and every remaining target produces two outputs with equal low bit. `Uniform.Paired` records the common multiplicity and the two disjoint output sets. `Atoms.oneType` combines the model and its transpose.
- Positions in `Digits` start at zero. `Tiling.crt` takes coprimality proofs for the three factors. In `Tiling.common` the sets `S`, `T` and `U` are already the reflected positions inferred from the spectrum. The complement is defined before the partner `X` is quantified.

The derivation of these inputs from spectral orthogonality remains in the paper. In particular, the construction in Appendices A–E, the filtering of the matrices, the construction of the projections and the analytic fibre argument are outside this formalization. The Lean statements make no claim about the unrestricted one-dimensional Fuglede conjecture.

OpenAI Codex assisted with the mathematical arguments, implementation and checks. The code is released under the [MIT license](LICENSE).
