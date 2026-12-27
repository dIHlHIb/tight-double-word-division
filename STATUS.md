# Partial Lean proof

The formal part concerns **nearest with ties to even**. It establishes the
strict inequality and agreement of the two algorithms in the coordinates of
§3. Optimality now follows from an even-precision family.
"PROVED" below refers to Lean. Nothing that is only assumed in Lean is called proved.

| Claim in the main paper | Lean coverage |
|---|---|
| Theorem 1, strict bound | **PROVED in part**: in reduced coordinates. The change of coordinates is by hand. [`Division.upper`](lean/Upper.lean) proves it for every p ≥ 4 in the positive binades under `Fine`. [`upperFine`](lean/Checks.lean) proves `Fine` and the result together for every k ≥ 1. |
| Theorem 1, limit of C_p and least constant 17/2 | **Least constant proved** by [least](lean/Sharp.lean) and upper. The limit over all p is not proved. |
| Corollary 2 | **PROVED in part**: same outputs and same bound, in reduced coordinates. [`equal`](lean/Connect.lean) proves equality of the traces, hence of the output pairs. The same inequality follows for DWDivDW1. No supremum is defined in Lean. |
| Lemma 3 | **PROVED in part**: in reduced coordinates. `connected` gives the trial quotient estimates, normalization, and all three product bounds via [`ProductData`](lean/Multiply.lean). |
| Lemma 4 | **PROVED in part**: the bound on the sum, in reduced coordinates. [`dependent`](lean/Correction.lean) proves the sum of the two error magnitudes is at most 2u² in the ordinary case. `facts` applies it to the actual operations. |
| §§4–5 | **PROVED in part**: enough for the bound. `exactPi`, [`last`](lean/Last.lean) and [`facts`](lean/Facts.lean) establish the exact identities needed by `five` in (4). `criterion`, `Facts.above` and `Facts.below` prove the bound by integer inequalities. The case estimates need not coincide with each displayed estimate in §5. |
| §§6 and 8 | **PROVED in part**: for p = 2k+2 with k ≥ 7, [`cells`](lean/Even.lean) and [`Cells.trace`](lean/FamilyTrace.lean) give the operations and output sum for explicit parameters, and [`gap`](lean/Even.lean) bounds the distance from 17/2. [`familyLower`](lean/Sharp.lean) deduces that A/B fails when 64B ≤ 2^k. One tuple at p = 53 is also checked. [`check53`](lean/Values.lean) checks selected intermediate values, agreement and the bound at one specified tuple. `fraction53` verifies its input conditions and exact error coefficient. Neither of these two derives the parameters from the general construction. |
| Remaining claims | **NOT covered**. The floor-based construction for general p and the limit of the full sequence of suprema have no Lean proof here. Neither do the variant counterexamples, grids, searches, implementation tests, the complex application or the separate [ties-away theorem](ties-away/README.md). |

## Reading the main statement

In [Division.lean](lean/Division.lean), `Upper` uses mathematical integers. Put
N = 2^p, u = 1/N, R = N²·2^k. Here R is a scale factor, distinct from the
paper's product sum h+l. Divide x,a,y,b and t by R to recover their values.
Divide every later trace field by R². Both high words lie in [R,2R) in ticks.
`valid` checks both format memberships and RN(high + low) = high. The resulting
sums X and Y are at least 1−u/2. Normalization is an input condition.

In [Binary.lean](lean/Binary.lean), a `Word` is a multiple of a power of two
with absolute multiplier at most N. This includes zero, short significands and
the endpoint N, which can be renormalized. `rn` uses spacing 1 for integral
magnitudes below N ticks, which are exact. Otherwise the spacing d satisfies
Nd/2 ≤ magnitude < Nd. `quant` chooses between adjacent multiples of d using
Euclidean division and chooses the even index at a midpoint, including for
negative inputs. `divide` performs the same test after multiplying the grid by
the positive denominator. The final integer division there is exact.

`Fine` asks that each nonzero exact quotient before rounding have magnitude at
least N ticks of its own output scale. Thus the tick size never truncates the
quotient's binade. For k ≥ 1 the proof in Checks.lean shows that δ is divisible
by N·2^k in product ticks, which suffices even if δ is tiny. For k = 0 the
original theorem retains the explicit condition. The two earlier examples
`example4` and `fraction53` check it with nonzero corrections.

The bridge to the original units is a hand argument, not a Lean proof. Change each pair's sign and
binary exponent to put each high word in [1,2). Nearest-even commutes with
these transformations. All quotient words scale by the ratio of the two
factors, all product and subtraction words by the numerator factor. The
relative error is unchanged. Choose k ≥ 1 large enough for all four finite
dyadics to be integral in the input unit. There is no bound on k. Lean does
not prove this change of variables from an external floating-point format.

`run false` follows DWDivDW2 in (1). `run true` uses the TwoSum residual in
DWDivDW1. The product and TwoSum residuals are exact differences by definition.
This assumes their specifications. It does not verify FMA, splitting or a
TwoSum implementation. The low product bt is rounded separately. All three
[`fast`](lean/Fast.lean) calls include both rounded subtractions. Neither the
output sum nor the error numerator is rounded. In ticks the strict test is

    2 N² |(z+w)(y+b) − (x+a)R²| < 17 (x+a)R².

Dividing by 2N²(x+a)R² gives exactly the stated relative-error bound.

## Checking

Run `sh check.sh` from the repository root with Lean 4.19.0 on PATH. Only its
bundled libraries are needed. The script compiles a fresh copy, prints axiom
reports and removes temporary files. The only permitted dependencies are
`propext`, `Classical.choice` and `Quot.sound`. No theorem uses
`Lean.ofReduceBool` or `native_decide`. [Evaluation.lean](lean/Evaluation.lean)
proves a shortcut for finding the spacing, falling back to the definition if
its candidate fails. The finite proofs use kernel reduction. The two `#eval`
lines print diagnostics and supply no proofs. The Lean sources and shell
script are MIT licensed. This guide is CC BY 4.0.

## Uniform sharpness

The unchanged paper predates this formalization. Its hand-only description
is superseded for the least coefficient in reduced coordinates. For each
positive denominator B, numerator A with 2A < 17B and starting precision,
`Division.least` gives a precision above or equal to that threshold and
a valid normalized tuple, proves Fine and trace agreement, and proves
strict failure of the bound A/B. The proof uses a subsequence and a
quantitative gap, with no assumption about convergence. See the
[Lean guide](lean/README.md).

Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
