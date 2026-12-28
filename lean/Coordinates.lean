import Checks
/-! The two divisions on signed integer inputs in a common arbitrary binary
unit. The first quotient has S ticks per unit, products S ticks per input
tick. The correction and final output have S*R ticks per unit. -/
namespace Division
open Binary

def signedDiv (N x y : Int) : Int :=
  if y < 0 then -divide N x (-y) else divide N x y

def compute (one : Bool) (N S R x a y b : Int) : Trace :=
  let t := signedDiv N (x*S) y
  let c := rn N (y*t)
  let e := y*t-c
  let v := rn N (b*t)
  let sf := fast N c v
  let hl := fast N sf.1 (rn N (sf.2+e))
  let pi := rn N (x*S-hl.1)
  let pi2 := x*S-hl.1-pi
  let d := if one then rn N (rn N (pi2-hl.2)+a*S) else rn N (a*S-hl.2)
  let delta := rn N (pi+d)
  let g := signedDiv N (delta*R) y
  let zw := fast N (t*R) g
  ⟨t,c,e,v,sf.1,sf.2,hl.1,hl.2,pi,d,delta,g,zw.1,zw.2⟩

def Enough (N S R x a y b : Int) : Prop :=
  let q := compute false N S R x a y b
  N*mag y ≤ mag (x*S) ∧ (q.delta=0 ∨ N*mag y ≤ mag (q.delta*R))

def Correct (N S R x a y b : Int) : Prop :=
  let q := compute false N S R x a y b
  compute true N S R x a y b = q ∧
    2*N*N*mag ((q.z+q.w)*(y+b)-(x+a)*(S*R)) < 17*mag (x+a)*(S*R)

/-- No binade restrictions on either high input. S and R can always be
chosen so that both quotient roundings have sufficient resolution. -/
def SignedUpper : Prop :=
  ∀ p : Nat, 4 ≤ p → let N := radix p
  ∀ x a y b : Int, x ≠ 0 → y ≠ 0 → valid N x a → valid N y b →
    (∃ S R, Pow S ∧ Pow R ∧ Enough N S R x a y b) ∧
    ∀ S R, Pow S → Pow R → Enough N S R x a y b → Correct N S R x a y b

end Division
