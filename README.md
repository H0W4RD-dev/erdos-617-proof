# Erdős problem 617 · The balanced colouring conjecture

[Read the proposed proof](Erdos-617-complete.pdf) · [Download the verification files](Erdos-617-checks.zip) · [Original problem](https://www.erdosproblems.com/617)

**Theorem claimed.** For every integer $r\ge 3$, every colouring of the edges of $K_{r^2+1}$ with $r$ colours has a set of $r+1$ vertices whose induced edges omit at least one colour.

This is the mathematical submission for JSP-000500. It is a proposed computer-assisted proof for the full range, submitted for independent review. The opening pages state the result, explain the method and give a reading order. The linked contents on pages 4–5 locate the arguments for each range. The common weighted elimination argument starts on page 231.

## Reproducing the calculations

The ZIP is also attached inside the PDF. It contains the mathematical sources, checkers, data, a contents index and a SHA-256 manifest. Extract it into a fresh directory and read its README. Use Python 3.10 or later with NumPy and SymPy and a Node.js installation with BigInt support. Keep Python assertions enabled.

```sh
python check_coverage.py
python replay.py --list
python replay.py all
```

The 107 commands ran locally in groups. The last row on page 196 gives the terminal box counts for intervals 6–10 at the stated cutoff of 0.07. The default run and the additional integer arithmetic check of those five intervals returned 12,220, 9,972, 12,001, 7,381 and 2,942. Reproducing these computations is one part of reviewing the proof. The mathematical reductions and the implementation of the bounds also require review.

## Attribution

H0W4RD-dev initiated and directed this project and is the submitting account. OpenAI Codex developed the mathematical argument, wrote the manuscript and checking programs, and ran the local checks under that direction. The manuscript credits prior results and references. No independent verification or prize decision is claimed.
