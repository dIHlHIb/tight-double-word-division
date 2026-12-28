# Lean results

The central statement is [Division.SharpCoefficients](lean/Coefficients.lean),
proved by `Division.coefficients`. All four algorithms have a strict bound
for every p ≥ 4 and a matching full-sequence lower bound. The signed
formulations are in [Main](lean/Main.lean) and [Uniform](lean/Uniform.lean).
No outside theorem is assumed. The operations specify exact residuals
and unrestricted exponents.

| Claim | Lean coverage |
|---|---|
| Theorem 1, strict bound and Corollary 2, agreement | [signedUpper](lean/Signed.lean) covers every p ≥ 4 and normalized signed pairs with nonzero high words. Both algorithms give the same trace fields. [upper](lean/Upper.lean) handles the positive binades and [upperFine](lean/Checks.lean) supplies the resolution condition there for k ≥ 1. |
| Theorem 1, limit of C_p and least coefficient | [fullLimit](lean/Both.lean) combines [Even](lean/Even.lean) and [Odd](lean/Odd.lean). [sharpSigned](lean/Main.lean) gives the same rational test in the signed model for positive comparison coefficients. |
| Lemmas 3 and 4, §§4–5 | [connected](lean/Connect.lean), [dependent](lean/Correction.lean), [last](lean/Last.lean) and [facts](lean/Facts.lean) prove the intermediate estimates used for the bound. The case estimates can differ from those in the paper. |
| §§6 and 8 | [Cells.trace](lean/FamilyTrace.lean) checks all roundings in the families. [check53](lean/Values.lean) and [fraction53](lean/Checks.lean) check a particular tuple and its coefficient. The proofs use explicit parameters instead of deriving them from the floor-based recipe. |
| DWTimesFP2 and DWTimesFP3, ties to even | [Division.Short.sharp](lean/ShortSharp.lean) proves the lower bounds 10 and 9. [Short.upper](lean/ShortUpper.lean) proves both strict bounds. [Short.fp2 and Short.fp3](lean/ShortMain.lean) give the signed results. |
| DWTimesFP1, ties away | [Division.Away.sharp](lean/AwaySharp.lean) proves the lower bound 9. [Away.upper](lean/AwayUpper.lean) proves the strict bound. [Away.result](lean/AwayMain.lean) gives the signed result. |

## Reading the main statement

[Coordinates](lean/Coordinates.lean) expresses x, a, y, b in a common
binary input tick. The tick does not enter the quotient. Write N = 2^p.
For the first quotient there are S ticks per unit, for products and
differences S ticks per input tick, and for the correction and final
output S·R ticks per unit. `Enough` requires the exact first quotient
and any nonzero exact correction to have magnitude at least N ticks
of their respective scales before rounding. The strict inequality is

    2 N² |(z+w)(y+b) − (x+a)S R| < 17 |x+a| S R.

[Signed](lean/Signed.lean) proves the existence of suitable powers of two
S, R for every input and proves the conclusion for all such choices.
The proof changes the signs and binades of the input pairs independently.
The observations that finitely many dyadics can be expressed in a common
tick and that dividing the displayed inequality gives the relative error
are the interpretation of these integer statements. There is no external
floating-point datatype or formal conversion from one.

## Reduced coordinates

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

For each rational A/B below 17/2 with B positive, `all_precisions`
produces a threshold P such that **every** p ≥ P has a valid tuple with
coefficient strictly larger than A/B. Together with the upper bound
this expresses convergence of the suprema without constructing real
numbers or invoking a completeness theorem. `Division.least` is the
earlier subsequence proof. The [Lean guide](lean/README.md) gives
the explicit parameters for all four lower bounds.

For the other three algorithms [Model.Sharp](lean/Uniform.lean) uses
the same scales and tests with the relevant coefficient K in place of
17/2. The model takes the midpoint rule for input normalization as well
as for the operations. [Model.Laws.upper](lean/Uniform.lean) transfers the
strict bound to signed inputs. Its premises are discharged for each model.
The lower bounds use the integer traces in ShortSpec and Away.
No equivalence with the separate rational evaluator in variants/Bounds.lean
is claimed. Searches, exhaustive grid coverage, finite exponents, hardware,
libraries and the complex application are outside these proofs.

Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
