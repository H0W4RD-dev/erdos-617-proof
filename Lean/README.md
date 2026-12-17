# Erdős problem 617 with only Mathlib

[Erdos617.lean](Erdos617.lean) proves the theorem directly. For every integer $r\ge3$, an $r$-coloring of the pairs of $r^2+1$ vertices has an $(r+1)$-element subset on which some color is missing. The theorem is named `Erdos617.erdos_617`.

This project imports Mathlib and its own modules. It has no dependency on a file containing the original conjecture, the challenge or the challenge support macros. The original problem file declares the same theorem names, so use this project separately from Formal Conjectures.

## Compile

With Git, elan and the pinned Lean toolchain, run these commands from the extracted directory.

```sh
lake exe cache get
lake build Erdos617
lake env lean Check.lean
```

The first command fetches the pinned dependencies and the Mathlib cache. The project sets serial elaboration for its proof modules. A full build can take several hours. The result of each module is cached by Lake. [Check.lean](Check.lean) applies the theorem to the written-out proposition and audits its constants, axiom dependencies and canonical type.

[Checks.json](Checks.json) records the local result and the [source type hash](https://github.com/conjectures-io/conjectures-tasks/tree/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8/versions/fc-v2-erdos617-erdos-617-321e66f647895cc6454329ce-formalized). To check the included file digests independently, run `python verify_files.py` with Python 3.11 or newer.

## Read the proof

The [reading guide](Guide.md) gives the case split, the weighted reduction, the induction for large $r$ and a worked example at 19 colors. [SourceMap.json](SourceMap.json) gives the correspondence to the single challenge submission. Each row covers the inclusive range from `first` to `last` in that source. Add `offset` to a line number in that interval to find it in the indicated module.

If you also have the challenge version, use the following command to compare the two source layouts. The check matches all chapter contents byte for byte. It also matches the final case split after the name of the cardinality hypothesis is changed from `hn` to `hV`. The explicit theorem header already introduces the parameters.

```sh
python verify_files.py --solution /path/to/Solution.lean
```

| Module | Contents |
|---|---|
| [Graph](Erdos617/Graph.lean) | The coloring reduction and the range through sixteen |
| [Weights](Erdos617/Weights.lean) | The minimal subgraph and its weighted version |
| [FixedPoint](Erdos617/FixedPoint.lean) | Fixed points, saddle points and admissible choices |
| [Replacement](Erdos617/Replacement.lean) | Ordered pairs and the independence bound |
| [Large](Erdos617/Large.lean) | The range from 1,000 onward and further estimates |
| [Coefficients](Erdos617/Coefficients.lean) | Arithmetic proofs for polynomials on boxes |
| [From160](Erdos617/From160.lean) | The range from 160 through 999 |
| [From70](Erdos617/From70.lean) | The range from 70 through 159 |
| [From56](Erdos617/From56.lean) | The range from 56 through 69 |
| [From46](Erdos617/From46.lean) | The range from 46 through 55 |
| [From35](Erdos617/From35.lean) | The range from 35 through 45 |
| [From24](Erdos617/From24.lean) | Induction for the range from 24 through 34 |
| [Comparison](Erdos617/Comparison.lean) | Signed coefficients and the final interval of a box |
| [FirstTables](Erdos617/FirstTables.lean) | The first set of certificates for 24 through 34 |
| [SecondTables](Erdos617/SecondTables.lean) | The second set of certificates and conclusion for 24 through 34 |
| [From17](Erdos617/From17.lean) | Discrete reductions for the remaining seven values |
| [SmallWeights](Erdos617/SmallWeights.lean) | The weighted argument for 17 through 23 |
| [LastTables](Erdos617/LastTables.lean) | Integer inequalities and the first parameter boxes |
| [LastReduction](Erdos617/LastReduction.lean) | How the inequalities imply the result for 17 through 23 |
| [Certificates](Erdos617/Certificates.lean) | The last parameter boxes and the 54 proofs |

## Other conclusions

The same root file also proves the three variants in [the original file](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/617.lean). The first two follow by specializing the upper bound to three and four colors. The third gives infinitely many counterexamples at $r^2$ vertices. In fact `Erdos617Boundary.threshold` gives the exact threshold for every prime power $r\ge3$.

The two-color case has a different answer. `Erdos617Boundary.two_colors` proves that a balanced two-coloring exists exactly up to five vertices.

## Credits

The question is due to Paul Erdős and András Gyárfás, [Split and balanced colorings of complete graphs](https://doi.org/10.1016/S0012-365X(98)00323-9). The initial graph estimates adapt [Robert Sneiderman's fixed-case work](https://github.com/Robby955/erdos-617-fixed-cases/tree/cutoff-2026-12-13) and retain the earlier credits. The fixed-point argument adapts [harfe's Lean formalization](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) with its MIT notice. The four statement headers in [Erdos617.lean](Erdos617.lean) are taken from the Formal Conjectures file linked above and supplied with their [Apache 2.0 license](LICENSE).
