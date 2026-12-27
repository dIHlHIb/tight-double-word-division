/- dIHlHIb. AI-assisted, no human review. MIT. Lean 4.19.0 with Std.
   The universal statements below are propositions, without proofs. -/
import Std

namespace ShortProduct
open Std.Internal

inductive Product where
  | fp2 | fp3

def K : Product → Rat
  | .fp2 => 10
  | .fp3 => 9

def mag (a : Rat) : Rat := if a < 0 then -a else a
def powTwo (j : Nat) : Rat := (2 ^ j : Int)

/-- Binary nearest, ties to even. The two log floors give a binade estimate
    that is exact or one too high. Round the signed grid index. -/
def rn (p : Nat) (a : Rat) : Rat :=
  if a = 0 then 0 else
  let b := powTwo a.num.natAbs.log2 / powTwo a.den.log2
  let step := (if mag a < b then b / 2 else b) / powTwo (p-1)
  let q := a / step
  let i := q.floor
  let f := 2 * (q - (i : Rat))
  if f < 1 ∨ (f = 1 ∧ i % 2 = 0) then (i : Rat) * step
  else ((i+1 : Int) : Rat) * step

structure Pair where
  hi : Rat
  lo : Rat

def Pair.val (x : Pair) : Rat := x.hi + x.lo

abbrev valid (p : Nat) (x : Pair) : Prop :=
  x.hi.den ≠ 0 ∧ x.lo.den ≠ 0 ∧ x.val ≠ 0 ∧
  rn p x.hi = x.hi ∧ rn p x.lo = x.lo ∧ rn p x.val = x.hi

def fast (p : Nat) (s f : Rat) : Pair :=
  let h := rn p (s+f)
  ⟨h, rn p (f - rn p (h-s))⟩

def divide (p : Nat) (m : Product) (x y : Pair) : Pair :=
  let R := rn p
  let t := R (x.hi / y.hi)
  let c := R (y.hi * t)
  let e := y.hi * t - c
  let r := match m with
    | .fp2 => R (e + R (y.lo * t))
    | .fp3 => R (e + y.lo * t)
  let h := fast p c r
  let d := R (x.lo - h.lo)
  let delta := R (R (x.hi - h.hi) + d)
  fast p t (R (delta / y.hi))

def score (p : Nat) (m : Product) (x y : Pair) : Rat :=
  powTwo (2*p) * mag ((divide p m x y).val * y.val / x.val - 1)

def MainBound : Prop :=
  ∀ (m : Product) (p : Nat), 4 ≤ p → ∀ x y : Pair,
    valid p x → valid p y → score p m x y < K m

def Sharp : Prop :=
  ∀ (m : Product) (q : Rat), q.den ≠ 0 → q < K m →
    ∃ p₀ : Nat, 4 ≤ p₀ ∧ ∀ p ≥ p₀, ∃ x y : Pair,
      valid p x ∧ valid p y ∧ q < score p m x y

-- Computation checks on the four maximizing inputs from check.py.
private def witness (p : Nat) (m : Product) (x y : Pair) (q : Rat) : Bool :=
  decide (valid p x ∧ valid p y ∧ score p m x y = q ∧ q < K m)

#guard witness 4 .fp2 ⟨5/4, -7/128⟩ ⟨11/8, 7/128⟩ (82/17)
#guard witness 4 .fp3 ⟨3/2, -5/128⟩ ⟨5/4, 15/256⟩ (972/187)
#guard witness 5 .fp2 ⟨11/8, -27/2048⟩ ⟨9/8, 15/512⟩ (19136/2789)
#guard witness 5 .fp3 ⟨11/8, -27/2048⟩ ⟨9/8, 31/1024⟩ (16736/2789)

/- Isolated integer lemma for d and delta, in units u².
   The link from the rational operations to these grids is by hand. -/
def dist (v : Int) := if v < 0 then -v else v

def toTwo (n v : Int) : Int :=
  if dist v ≤ n then v else
  2 * ((v+1)/2 - if v%4 = 1 then 1 else 0)

def toFour (n v : Int) : Int :=
  if dist v ≤ 2*n then toTwo n v else
  4 * ((v+2)/4 - if v%8 = 2 then 1 else 0)

private theorem first (n v : Int) :
    dist (toTwo n v - v) ≤ 1 ∧ (toTwo n v = v ∨ toTwo n v % 4 = 0) := by
  unfold toTwo
  split
  · simp [dist]
  · split <;> unfold dist <;> split <;> omega

private theorem second (n v : Int) :
    dist (toFour n v - v) ≤ 2 ∧ (v % 4 = 0 → toFour n v = v) := by
  unfold toFour
  split
  · have h := first n v
    unfold dist at h ⊢
    split at h <;> split <;> omega
  · split <;> unfold dist <;> split <;> omega

-- For the application |v| ≤ 2n and |pi + toTwo n v| ≤ 4n.
theorem joint (n v pi : Int) (hp : pi % 4 = 0) :
    dist (toTwo n v - v) + dist (toFour n (pi + toTwo n v) - (pi + toTwo n v)) ≤ 2 := by
  have h := first n v
  have k := second n (pi + toTwo n v)
  have z : ∀ a : Int, a = 0 → dist a = 0 := by intro a ha; simp [ha, dist]
  rcases h.2 with eq | grid
  · rw [z _ (by omega)]
    omega
  · have eq := k.2 (by omega)
    rw [z (toFour _ _ - _) (by omega)]
    omega

#print axioms joint
end ShortProduct
