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
The limit for the full sequence of precision-specific suprema is still
a paper result.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
