# How the product changes corrected double-word division

dIHlHIb · AI used for the analysis, text and code. No human review.

Divide the high words, multiply back and correct once. With ties to even,
the least uniform coefficient depends on how the low product is added.

| Product in DWDivDW2 | How to form $r$ | Strict relative error bound |
|---|---|---|
| DWTimesFP2 | Round $bt$, then add $e$ and round again | $10u^2$ |
| DWTimesFP3 | Round $e+bt$ once with an FMA | $9u^2$ |

The [main paper](../paper.pdf) gives one binary64 input per row that
rules out the longer product's coefficient of 8.5. Here we prove both
ceilings and show that the worst error divided by $u^2$ tends to the
listed coefficient as precision increases. The examples are members
of the two families below. The [ties-away result](../ties-away/README.md)
uses a different product and a different rounding rule.

## Assumptions and operations

Use binary precision $p\ge4$ including the leading bit, $u=2^{-p}$,
$U=u^2$, unbounded exponents and nearest-even rounding $R$ throughout.
The four inputs are words. The nonzero sums $X=x+a$ and $Y=y+b$ satisfy
$R(X)=x$ and $R(Y)=y$. Use the exact product residual (an FMA is fine).
Use precisely these roundings.

~~~text
t = R(x/y)
c = R(y*t)               e = y*t - c
r = R(e + R(b*t))        for FP2
r = R(e + b*t)           for FP3 instead
(h,l) = FastTwoSum(c,r)
pi = R(x-h)              d = R(a-l)
delta = R(pi+d)          g = R(delta/y)
(z,w) = FastTwoSum(t,g)
~~~

For the exact sum $Z=z+w$, we claim $|ZY/X-1|<KU$, where
$s=1$ for FP2, $s=0$ for FP3 and $K=9+s$.
The standard FastTwoSum identity used below is that for $|v|\ge|w|$,
$h'=R(v+w)$ and $\ell'=R(w-R(h'-v))$ satisfy $h'+\ell'=v+w$.
See the [2017 paper](https://doi.org/10.1145/3121432), §§1, 4 and 7
for the primitives and algorithm numbers.

## Proof of the bounds

Change signs and scale each input pair separately by a power of two
to get $1\le x,y\le2-2u$. Rounding commutes with these changes.
The product and remainder scale like $X$, and the trial quotient,
correction and output like $X/Y$. In particular the relative error
is unchanged. Now $|a|,|b|\le u$, $X\ge x-u$ and $X\ge1-u/2$
(the predecessor of 1 is $1-u$).

**How far can the product move?** We have $1/2\le t\le x$ and
$|yt-x|\le yu$ (at most $yu/2$ if $y>x$). Thus $1-2u<yt<2$,
$|e|\le u$ and the argument rounded to $r$ has magnitude at most
$(1+t)u$, since $tu$ itself is a word. Hence $|r|\le3u<c$.
Write $B=c+r=h+\ell$. We will use two bounds.

* If $y\ge x$, then $t\le1$ and $|r|\le2u$. Here $c=x$ except
  possibly at $x=1$, $c=1-u$. In that case $e>0$ since $yt>1-u$,
  so $r\ge-u$. Thus $|B-x|\le2u$. The same distance bound holds
  for $y=1$ since then $c=x$, $e=0$ and $|r|\le tu$.
* If $1<y<x$, then $x\ge1+4u$ and $c$ is $x$ or $x\pm2u$.
  Also $y+t\le y+x/y+u\le1+x+u<3$, using $(y-1)(x-y)\ge0$.
  When $c=x+2u$, we have $e\le(y-2)u$, so $r\le u$ by monotonicity.
  When $c=x-2u$, the reverse argument gives $r\ge-u$.
  In all three cases $|B-x|\le3u$.

In particular $1-3u\le B\le2+u$. Even at the upper end,
$h\le2$ and $|\ell|\le u$ since the next word above 2 is $2+4u$. Hence
$|x-h|\le4u$, and $x-h$ is an integer multiple of $u$ and exactly
representable. This also makes the extra subtraction residual in
DWDivDW1 zero, so its correction with the same product agrees.

**Size of the correction.** Let $k=3$ in the first case and $k=4$
in the second. Then $|\pi+(a-\ell)|=|X-B|\le ku$.
The endpoints $\pm ku-\pi$ are multiples of $u$ of magnitude at most
$8u$, hence words. Rounding $a-\ell$ between them gives
$|\pi+d|\le ku$, so $|\delta|,|g|\le ku$. Thus $|g|<t$ and $Z=t+g$.

In units of $U$ let $P,E,F,G$ be the magnitudes of the errors
$B-Yt$, $d-(a-\ell)$, $\delta-(\pi+d)$ and $g-\delta/y$, respectively.
Since $ZY-X$ is the negative of the first error plus the next two,
plus $y$ times the last and $bg$, we have

$$
 |ZY-X|/U\le J=P+E+F+yG+|g|/u .
$$

When the unrounded magnitude is at most $u,2u,4u$, the rounding error
is at most $U/2,U,2U$ respectively, by the spacing below each threshold.
Thus $P\le2+s$ (including $s$ for rounding $bt$). Since
$|a-\ell|\le2u$, $|d|\le2u$ and $E\le1$. Also $F,G\le2$,
with $G\le1$ if $|\delta|\le2yu$.

**Two dependent roundings.** If $|a|\ge u/2$ and $|r|\ge u$,
then $a,r,c,h$ and hence $a-\ell$ are multiples of $U$.
If forming $d$ is inexact, its argument has magnitude between $u$
and $2u$ and is exactly halfway between multiples of $2U$.
The even choice makes $d$ a multiple of $4U$. So is $\pi$.
Then $\pi+d$ is exact since its magnitude is at most $4u$.
Consequently $E+F\le2$ whether or not $d$ was exact.

**When $y=1$**, $r=R(bt)$ and $g=\delta$, so $J\le1+1+2+4=8<KX$.

**When $y\ge x$**, $P\le1+s/2$. If $y\ge3/2$ or $|\delta|\le2u$,
then $G\le1$ and $|g|\le2u$. Thus $J\le8+s/2<KX$.
Otherwise $P+E+F\le 7/2+s/2$ for the following reasons.

* For $|r|<u$, the argument rounded to $r$ also has magnitude below
  $u$, saving $1/2$ in $P$. For $|r|\ge u$ and $|a|\ge u/2$,
  the two dependent roundings save a full unit.
* For $|a|<u/2$, we show $|a-\ell|\le u$, so $E\le1/2$.
  Since $x\pm2u$ are words and $|B-x|\le2u$, $|\pi|\le2u$.
  As $|\delta|>2u$ and $|d|\le2u$, $\pi,d$ are nonzero with
  the same sign as $a-\ell$. If $|\pi|=2u$, then $\ell$ is zero or
  has the sign of $\pi$ since $|\pi-\ell|\le2u$.
  Hence $|a-\ell|\le|a|$. The only other possibility is
  $|\pi|=u$, forcing $x=1,h=1-u$ and $|\ell|\le u/2$.

Now $|g|/u\le3/y+2u$ and $2y+3/y\le5$ on $[1,3/2]$.
So $J\le 17/2+s/2+2u<K(1-u/2)\le KX$.

**When $1<y<x$**, set $T=P+E+F\le5+s$ and $A=|a|/u$.
If $x\ge3/2$, $J\le5+s+2x+4<K(x-u)$.
For $x<3/2$ we have $T+A\le5+s$.

* If $|r|<2u$, the last rounding of the product costs at most one
  unit, giving $T\le4+s$.
* For $|r|\ge2u$ and $A\ge1/2$, use the dependent roundings.
  For $|r|\ge2u$ and $A<1/2$, $|r|\le5u/2$ since $t\le x$.
  Both $c\pm2u$ are words in $[1,2]$. One lies within $u/2$ of
  $B$, so $|\ell|\le u/2$, giving $E\le1/2$.

Finally $|\delta|\le(y+A+t)u+TU$, by expanding around $x-yt$.
Hence $|g|/u\le1+(A+t+Tu)/y+2u\le1+A+x+8u$. This gives

$$
 J\le6+s+3x+8u,\qquad
 K(x-u)-J\ge(K-3)(x-1)-(K+8)u\ge(3K-20)u>0 .
$$

This proves the strict bounds.

## Why neither constant can be lowered

Take high words just above 1, a positive numerator tail just below
$u$ and a negative denominator tail just above $-u$. The trial division
rounds down. Choose the tails so the product rounds toward zero in
its negative low part and both correction steps round down. All these
losses then have the same sign in the quotient.

For **every** $p\ge16$, let $N=2^p$, $S=\sqrt N$ and

$$
 j=2(\lfloor S/8\rfloor+1),\quad i=\lfloor N/(4j)\rfloor+1,\quad
 q=4ij-N,\qquad k=i+j+1 .
$$

Take $D$ to be the greatest multiple of eight strictly below
$5(N+2j)/j-6j$. Choose $L$ and a displacement $C$ as follows.

* FP2 uses the least integer $L>N/(2i)$ congruent to $2i-q-4$
  modulo eight. Put $C=2i-L-q-4$, a multiple of eight.
* FP3 uses $L=2$ for even $i$ and $L=4$ for odd $i$.
  Put $C=2i-L-q-2$, a multiple of four.

With $m=D+C-2$ take

$$
 x=1+2ku,\qquad a=(N-m)U,\qquad y=1+2ju,\qquad b=-(N-L)U .
$$

Here are explicit size checks. Since $S\ge256$,
$S/4<j\le S/4+2\le0.26S$, $S-8<i\le S+1$ and
$0<q\le4j\le S+8$. Thus $k<2S$ and
$0<L\le N/(2i)+8\le0.55S$. Substitution gives
$0<0.45S-28<C<3S$ and $17S<D<20S$.
Hence $0<L,m<N/2$. The inputs are words and normalized.

**Product.** For $t_0=1+2iu$, $x-yt_0=(N-q)U$ is between 0 and
$u$, so $t=t_0$, $c=x$ and $e=-(N-q)U$. Set $\rho=2iL/N$.
In units of $U$, the magnitude of $bt$ is $N+2i-L-\rho$.
In the following calculations the spacings above $N$ and $2N$
in these units are two and four, respectively.

* FP2 has $1<\rho\le1+16i/N<2$. Since $2i-L$ is even, the magnitude rounds to
  $N+2i-L-2$. Adding $e$ gives magnitude $2N+C+2$, a tie
  that rounds to $2N+C$ since eight divides $C$.
  The total loss in magnitude is $4-\rho\to3$.
* FP3 has $0<\rho\le8i/N<1$. The magnitude of $e+bt$ is
  $2N+C+2-\rho$, which rounds to $2N+C$. The loss is $2-\rho\to2$.

**Correction.** Thus $r=-(2N+C)U$, $h=x-2u$, $\ell=-CU$,
$\pi=2u$ and $d=(N-D+2)U$ exactly. The sum $\pi+d$ is at a
midpoint. Since eight divides $D$, $\delta=(3N-D)U$.
The last division has

$$
 \frac{\delta}{yU}=3N-D-6j+V,\qquad V=\frac{2j(D+6j)}{N+2j},
 \qquad 0<10-V\le\frac{16j}{N+2j}.
$$

The last inequalities follow from the strict choice of $D$.
Here $6<V<10$, $3N-D-6j$ is a multiple of four
and this quotient in units of $U$ lies between $2N$ and $3N$.
So $g=HU$ for $H=3N-D-6j+8$.

In order, the signed contributions to $(ZY-X)/U$ are

$$
 \rho-(2+2s),\quad 0,\quad -2,\quad y(8-V),\quad -(1-Lu)Hu .
$$

They tend to $-(2+s),0,-2,-2,-3$, and $X\to1$. The coefficient
therefore tends to $9+s$ from below. This works through both odd
and even precisions, so the supremum at precision $p$ also tends to
$9+s$. No fixed-precision maximum follows from the limit.

## Checks and scope

Run `python3 check.py` with Python 3.12. The [checker](check.py)
uses exact fractions to verify each family trace and the signed terms
for every $p$ from 16 through 400. At $p=53$ it prints the input words,
exact coefficients and rounded values in the [main table](../README.md).
The same inputs can distinguish the operation orders. Compare the exact
sum of the two returned words against the exact quotient. The entries
are $|ZY/X-1|/U$, rounded for display.

| Input at $p=53$ | Evaluated with FP2 | Evaluated with FP3 |
|---|---:|---:|
| FP2 family | 9.9999994127 | 1.9999995813 |
| FP3 family | 0.9999996735 | 8.9999995049 |

A separate integer calculation in the same script finds the following maxima.

| Precision | FP2 | FP3 |
|---|---:|---:|
| 4 | 82/17 | 972/187 |
| 5 | 19136/2789 | 16736/2789 |

**Coverage.** For each scaled high word the checker lists every allowed
low word outside $[-U/16,U/16]$ and keeps the whole central interval,
including zero. For fixed high words $r$ increases weakly with $b$,
so equal endpoint values allow cells to be merged. The code checks
that $h$ agrees at both ends of each resulting interval. Thus $\ell$
increases weakly with $b$ and $Z=t+g$ increases weakly with $a$ and
decreases weakly with $b$. Bounding positive $Z,Y,1/X$ separately by
their endpoint values encloses $ZY/X$ throughout each rectangle.
For each largest enclosure the fraction calculation attains the bound
at a valid corner. This includes arbitrarily small low words.

Run `lean -j1 Bounds.lean` with Lean 4.19.0 and Std.
[MainBound and Sharp](Bounds.lean) state the claims. The file proves
the integer rounding lemma `joint` and evaluates four witnesses.
From the repository root, `sh check.sh` also verifies
[Division.Short.sharp](../lean/ShortSharp.lean) for both product orders.
Every rational below the listed coefficient is exceeded at each sufficiently
large precision in the [integer model](../lean/ShortSpec.lean). [Short.fp2 and Short.fp3](../lean/ShortMain.lean) prove the strict upper
bounds and matching lower bounds for signed inputs. Equivalence to
Bounds.lean and the grid coverage argument are still by hand.

## Earlier results and use

* [The 2017 analysis](https://doi.org/10.1145/3121432), Theorems 4.2
  and 4.3, bounds the relative errors of the two **products** by
  $3u^2$ and $2u^2$ respectively. Theorem 7.1 gives
  $15u^2+56u^3$ for $p\ge7$ for the printed divisions using FP1.
  The remark after Algorithm 17 suggests FP3. The
  [survey, Table 5.1](https://doi.org/10.1017/S0962492922000101)
  and [2026 complex division, Algorithm 6](https://arxiv.org/pdf/2611.08371#page=9)
  retain the FP1 division bound.
* [Kairn's Div22.v](../ties-away/README.md#prior-work-and-scope)
  (source link there, `div_2_2_correct`) uses FP3. For $p\ge7$ it
  allows gradual underflow with absolute error bounded by
  $(15+56u)u^2|X/Y|+\eta+2\eta/|y|$, where $\eta$ is the smallest
  positive word. Our 9 applies only in the unbounded-exponent model.
* QD's optional [sloppy_div](https://github.com/BL-highprecision/QD/blob/c0f186e521ed2715c5870fc25e358b3afb1ae53f/include/qd/dd_inline.h#L318-L340)
  uses [this product step](https://github.com/BL-highprecision/QD/blob/c0f186e521ed2715c5870fc25e358b3afb1ae53f/include/qd/dd_inline.h#L213-L221).
  With exact residuals and scaling, FP2 applies if the multiply and add
  there round separately. Fusing just that pair gives FP3. This lets
  maintainers select a bound and test the operation order. It says
  nothing about `accurate_div` or the instructions in a given build.

We found no earlier sharp division bounds for these two orders.
Code is MIT and text CC BY 4.0 under the repository licences.
