# The balanced colouring conjecture of Erdős and Gyárfás

**Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer**

[Paper (214 pages)](Erdos-617-complete.pdf) · [Lean theorem and proof](Lean/Erdos617.lean#L30-L51) · [Build instructions](Lean/README.md) · [Problem 617](https://www.erdosproblems.com/617)

Theorem 1 states that for every integer $r\ge 3$, every $r$-colouring of the edges of $K_{r^2+1}$ has $r+1$ vertices whose induced edges omit a colour. Page 2 maps the ranges to the corresponding sections. Section 59 assembles the proof.

## Formal proof

The standalone [Lean project](Lean/) proves the same statement with a different subdivision of the finite ranges. Its only external library dependency is Mathlib. From the repository root, run

```sh
cd Lean
lake exe cache get
lake build Erdos617
lake env lean Check.lean
```

The [local audit](Lean/Checks.json) recorded a successful build and found only `propext`, `Classical.choice` and `Quot.sound` in the dependencies of `Erdos617.erdos_617`. The formal proof does not use the external calculations below.

## Reproducing the calculations

The [supplementary calculations](Erdos-617-checks.zip) accompany the computer-assisted argument. The included source notes use the earlier pagination and section names. For the current paper use the PDF above. Extract the supplement and follow its README with Python 3.10 or later, NumPy, SymPy and Node.js with BigInt support. Keep assertions enabled.

```sh
python check_coverage.py
python replay.py --list
python replay.py all
```

The 107 commands ran locally in groups. The argument and calculations are submitted for independent review.

## Attribution

The paper lists Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer in alphabetical order. Will Howe ([H0W4RD-dev](https://github.com/H0W4RD-dev)) initiated and directed the project and submits the formalization. OpenAI Codex developed the mathematical argument, prepared the manuscript and verification programs, implemented the Lean proof and ran local checks under that direction. The [Lean credits](Lean/README.md#credits) identify the earlier contributions and licenses. No independent verification or award decision is claimed.
