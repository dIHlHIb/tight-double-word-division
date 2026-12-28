# Division in integer coordinates

From the root run `sh check.sh` with Lean 4.19.0, optionally setting
`LEAN` to its absolute path. See [STATUS](../STATUS.md) for the model,
normalization and the earlier strict upper bound.

## Lower examples

[Even](Even.lean) specializes the construction of Section 6 to
d = 2^k, k ≥ 7, p = 2k+2, N = 4d². The choices are
i = d−1, j = d+2, L = 3d+7, d₀ = 14d−48, m = 9d−54.
The proof uses the explicit integers directly. It does not have to compute
a square root or show that the floor-based recipe chooses them.

[FamilyTrace](FamilyTrace.lean) derives the two divisions, both midpoints,
the product residual, Fast2Sum operations and output sum from integer
inequalities. `cells` proves every one of those inequalities. The input
scale is R = N². Both input pairs are valid and the `Fine` condition is
proved for each tuple. The output sum in product ticks is (t+U)R.
Consequently the coefficient is the magnitude of
X·R − (t+U)Y divided by X, with X and Y in input ticks.

[Sharp](Sharp.lean) proves that any rational A/B below 17/2 fails at
arbitrarily large precisions. It suffices to take d ≥ 64B and d ≥ 128.
The worked applications beat 8 at p = 16 and 849/100 beyond a prescribed
minimum precision of 53. Along this subsequence the gap is less than 32/d.
[Odd](Odd.lean) treats p = 2k+3 with i = d, j = 2d+1, L = 6d+1,
m = 4d−14. [Both](Both.lean) combines the gap estimates for the two
parities to prove [FullLimit](Limit.lean).

## Signed coordinates

[Coordinates](Coordinates.lean) defines the input and output units and
the strict inequality. [Rescale](Rescale.lean) transports rounding cells
including their midpoint parity. [Signs](Signs.lean) and
[Transform](Transform.lean) move the two signed pairs independently.
[Signed](Signed.lean) proves the reduction and the existence of grids.
[Main](Main.lean) puts the upper and lower tests in this same model.

## Other coefficients

[ShortSpec](ShortSpec.lean) and [Away](Away.lean) specify the other
operations and separate the propositions `Bound` and `Sharp`. The latter
is the lower bound alone. In each group the Trace file checks each
rounding from inequalities, Gap converts the resulting discrepancy into
a strict counterexample to a proposed coefficient, Family proves the
inequalities for both parities, and Sharp quantifies over p.

For the shorter products use p = 2k+4 or 2k+5 with i = 4d−7 or 8d−15
respectively, j = d+2. For ties away use p = 2k+6 or 2k+7 with
i = 16(d−1) or 32(d−1), j = d+1. All use d = 2^k ≥ 128.
The traces include the input normalization tests and the resolution
tests on the quotients. The proofs use integer inequalities throughout.

## Matching bounds

For FP2 and FP3, [ShortProduct](ShortProduct.lean) bounds the movement
of the product by rounding between representable endpoints.
[ShortCorrect](ShortCorrect.lean) accounts for dependent midpoint
decisions. ShortTotals and ShortFacts connect those estimates to the
operations. ShortEstimate and ShortMargins combine the error terms for
[ShortUpper](ShortUpper.lean).

For ties away, [AwayGrid](AwayGrid.lean) proves the grid and nearest
properties, and [AwayFast](AwayFast.lean) proves the exact sum identity.
AwayTrial and AwayLast handle the divisions. In [AwaySparse](AwaySparse.lean)
and [AwayProduct](AwayProduct.lean) a product error above u² forces the
leading word to be at least one and the sum to lie within 2u of the
input high word. [AwayAdjust](AwayAdjust.lean) uses this to bound the
combined product and correction costs by 4u². It also handles the
one-sided spacing at one. AwayFacts, AwayEstimate and
[AwayUpper](AwayUpper.lean) apply the estimates to the division.

[Uniform](Uniform.lean) gives the common reduction for these three orders.
[ShortMain](ShortMain.lean) and [AwayMain](AwayMain.lean) prove every
premise, using [AwayScale](AwayScale.lean) for ties away.
[Coefficients](Coefficients.lean) combines all four results.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
