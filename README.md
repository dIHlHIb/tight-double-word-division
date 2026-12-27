# A sharp uniform error bound for the double-word divisions DWDivDW1 and DWDivDW2

A double-word number is an unevaluated sum of two floating-point numbers. This note
is about one way to divide two of them: divide the high words, multiply back, correct
once (Algorithms 16 and 17 of Joldeş, Muller and Popescu, with the product DWTimesFP1).

The paper is [`paper.pdf`](paper.pdf) (LaTeX source beside it).

## What was known

- [Joldeş, Muller and Popescu (2017)](https://doi.org/10.1145/3121432), Theorem 7.1:
  relative error at most `15u² + 56u³` for precision `p ≥ 7`, with `u = 2⁻ᵖ`, and a
  binary64 example near `8.465u²`.
- [Muller and Rideau (2022)](https://doi.org/10.1145/3484514) formalized these theorems in
  Coq and kept that bound. So do the survey of
  [Boldo, Jeannerod, Melquiond and Muller (2023)](https://doi.org/10.1017/S0962492922000101) and
  [Stloukal and Jézéquel (November 2026)](https://arxiv.org/abs/2611.08371), who use
  DWDivDW2 for complex division and name a tighter bound for double-word division as future work.
- Other algorithms have other constants: `9.8u²` for DWDivDW3, and `7.8u²` for a
  division that needs a correctly rounded `ab+cd+e` operator
  ([Hubrecht, Jeannerod and Muller, 2024](https://doi.org/10.1109/ARITH61463.2024.00015)).

## What is new, as far as we could find

For every `p ≥ 4`, for the exact sum `Z` of the two output words,

    |Z·Y/X − 1| < 8.5 u²

and `8.5` is the smallest constant **for this algorithm** that holds uniformly in `p`. A family of
inputs approaches it as `p` grows. It is not the smallest published constant of any double-word division.

**Assumptions.** Radix 2, rounding to nearest with **ties to even**, normalized nonzero inputs,
no underflow or overflow, an exact TwoProd (with FMA or with Dekker's splitting), and no contraction of
the other operations into an FMA.

These are needed. The paper gives explicit inputs that break the bound

| change | error / u² |
|---|---:|
| ties away from zero, `p = 24` | 8.978860 |
| product DWTimesFP2 instead of DWTimesFP1, binary64 | 9.9999994 · [sharp coefficient 10](variants/README.md) |
| product DWTimesFP3 (contracts `e + b*t`), binary64 | 8.9999995 · [sharp coefficient 9](variants/README.md) |
| normal binary64 inputs with an underflow inside | about 6·10¹⁵ |

## Partial Lean proof

[STATUS.md](STATUS.md) maps the statements to the [Lean sources](lean). With
Lean 4.19.0 and its bundled Std installed, run

    sh check.sh

The script uses a temporary directory and prints the axioms of the main results.
It needs no downloads. Set `LEAN` to the absolute path of the executable if needed.

Lean proves the **strict 8.5u² upper bound** and equality of the two algorithms
for every p ≥ 4 in the paper's reduced coordinates, with both high words in
[1,2). Low words may have either sign and be arbitrarily small. The sign and
power-of-two reduction in §3 is a hand argument. Lean uses the specified exact
residuals and checks the individual roundings, including midpoint parity.

In addition to the checked p = 53 example, Lean proves **8.5 is the
least uniform coefficient**. An [explicit even-precision family](lean/README.md)
beats every smaller rational bound at arbitrarily large precisions.
The limit over all precisions remains a hand argument. The ties-away
paper, other product orders, exponent limits, software and hardware tests and
complex-division consequence are outside this proof. The accompanying papers
describe the original hand proofs and predate this addition.

## Reproduce

A C11 compiler with binary64 and `fma`, and Python 3.9 or later, nothing else. The run usually takes
under a minute.

    sh reproduce.sh

| file | what it does |
|---|---|
| `check.py` | exact rational simulation of every rounded operation: the family for every `p` from 7 to 400, the four examples above, the large values in the paper, and equality of DWDivDW1 and DWDivDW2 on all these inputs |
| `native.c` | hardware evaluation of the binary64 examples; grids for `p = 3, 4, 5, 6` with all high words and all low words that are zero or in `[u², u]`, up to 151,782,400 inputs, comparing DWDivDW1 with DWDivDW2 on each |
| `vectors.csv` | `x,a,y,b` for the example of the 2017 paper and for the new family at `p = 53` |

Expected coefficients for `vectors.csv`: `8.465575294423054` and `8.499999619495341`.

The paper needs only a LaTeX kernel and `amsmath`: `pdflatex paper.tex` (twice). The class file
`note.cls` is included. The PDF here was made with a XeTeX-based engine and other fonts, so line
breaks will differ.

## Limits

- The largest error at a fixed precision such as `p = 53` is not determined.
- For ties away from zero the sharp uniform constant is 9. The proof is in [`ties-away`](ties-away/README.md).
- The paper proves the family for large `p` without an explicit starting precision, and `check.py` checks it for `p = 7` to `400`. The Lean proof covers an explicit version for even `p ≥ 16`.
- The grids leave out tiny nonzero low words. The proof covers them.
- The hand proof covers the whole theorem. The Lean proof covers the upper bound and uniform sharpness in scaled coordinates.
- Whether a library follows this exact sequence of operations must be checked for that library.
- No statement is made about speed, typical errors, or accuracy relative to other division algorithms.
- An unnoticed earlier proof is possible; please open an issue if you know one.

## How this was made

The proofs, the programs and the text were produced with heavy use of AI systems. Two independent AI
reviews re-derived the proof and tested it with their own programs, and the four examples
in the table above come from them. An independent AI review also compared the Lean statements
with the paper, rebuilt the proofs and tested stronger statements. An independent AI reader compared the added Lean statements with the text. **No human expert and no journal has reviewed this work.**

## Licence

Code: MIT ([`LICENSE`](LICENSE)). Paper and text: CC BY 4.0 ([`LICENSE-TEXT.md`](LICENSE-TEXT.md)).
Citation data: [`CITATION.cff`](CITATION.cff).
