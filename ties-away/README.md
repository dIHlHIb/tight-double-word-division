# A sharp bound for corrected double-word division with ties away from zero

[Manuscript](paper.pdf) · [Source](paper.tex)

## Prior work and scope

[Joldeş, Muller and Popescu, Algorithms 7 and 17](https://doi.org/10.1145/3121432) give this order. Their Theorem 7.1 uses 15u² + 56u³. See also [Muller and Rideau](https://doi.org/10.1145/3484514), [Boldo et al.](https://guillaume.melquiond.fr/doc/23-actanum.pdf) and [Stloukal and Jézéquel](https://arxiv.org/abs/2611.08371). [Kairn, Div22.v](https://github.com/danielepanozzo/kairn/blob/main/proofs/theories/Div22.v) uses a different product, DWTimesFP3. We did not find a sharp uniform bound for midpoint ties away in the specified order.

This is a follow-up to the author's [analysis for ties to even](../README.md), where the constant is 8.5. It shares the error decomposition and elementary estimates. The new steps are the joint bound in Section 3 and the double-tie construction in Section 5. The tie-rule question and a 24-bit counterexample for the even-rule guarantee came from an independent AI review of the earlier result.

## Statement

Binary precision p ≥ 4, u = 2⁻ᵖ, unbounded exponents. All roundings are to nearest, ties away from zero, including the input normalization convention. For nonzero normalized pairs X = x+a, Y = y+b the exact real sum Z of the output words satisfies

    |ZY/X − 1| < 9u².

No smaller coefficient works uniformly. The order in equation (1) is DWDivDW2 with DWTimesFP1. In particular bt is rounded separately and the product residual is exact.

## Lean coverage

From the repository root run `sh check.sh` with Lean 4.19.0.
[Division.Away.sharp](../lean/AwaySharp.lean) proves that every rational
below 9 fails at each sufficiently large precision. The [model](../lean/Away.lean)
rounds midpoint ties away from zero throughout, including normalization.
[Division.Away.result](../lean/AwayMain.lean) combines the strict
upper bound with this lower bound in signed coordinates.

## Reproduction

Run `sh reproduce.sh` here with a POSIX shell, cc supporting C11 with binary64 and fma, and Python 3.9 or later with assertions enabled. No dependencies or external services are required. The run should take less than five minutes.

- [check.py](check.py) uses exact rationals and quotient rounding by magnitude to check the identity and its five terms at each p from 10 through 400. It also perturbs the low words and changes signs and scales. The coefficient for p = 53 is approximately 8.999999502156141. The script prints the exact fraction and gap to 9 so that rounding to 9.0 in display arithmetic is unambiguous.
- [independent.c](independent.c) starts from the hexadecimal binary64 input in Section 6. It uses the processor's nearest-even operations and corrects exact midpoint cases in software using the signed residual from TwoSum or fma. The quotient cannot tie. All 14 intermediate and result words agree with rational execution. This test does not require a native ties-away arithmetic mode.
- The C program independently visits all normalized pairs with each high word in [1,2) and each low zero or of magnitude in [u²,u]. At p = 4 and 5 the grids have 270,400 and 6,635,776 entries with peak coefficients 736/135 and 8768/1441. Scaled dyadics in these grids fit in binary64 for the trial products and sums. The two divisions are of p-bit words. A ratio of two such significands, after binary scaling, is separated from a midpoint by at least the reciprocal of the product of their grid denominators, much more than a binary64 rounding step here. The rational checker independently evaluates the reported peak inputs.
- To rebuild the manuscript run `pdflatex paper.tex` twice in a standard TeX Live installation.

## Limits and review

The grids omit arbitrarily small low words, which are covered by the hand proof. The exact maximum at fixed precision is undetermined here. Changes to the rounding policy or product order and exponent limits need separate analysis.

Author dIHlHIb. AI systems were used extensively to produce the proofs, programs and text. An independent AI review re-derived this proof line by line and tested the bound with its own exact program at p = 4, 5 and 6. No human expert or journal has reviewed this work. Code is under MIT and prose under CC BY 4.0, as set out in [LICENSE](LICENSE).
