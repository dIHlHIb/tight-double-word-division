import Scale
open Binary
namespace Division

/-- RN of x/y in result ticks. y is a positive integer. Choose the tick fine
enough that a nonzero exact quotient has magnitude at least N ticks. -/
def divide (N x y : Int) : Int :=
  let d := step (N*y) (mag x)
  quant (d*y) x / y

theorem divide_cell {N x y : Int} (n : Prec N) (p : 0 < y) :
    let d := step (N*y) (mag x)
    Pow d ∧ mag x < N*y*d ∧ (d=1 ∨ N*y*d ≤ 2*mag x) ∧
      Cell (d*y) x (divide N x y * y) := by
  obtain ⟨h,u,l⟩ := spacing (Int.mul_pos n.pos p) (bounds x).1
  have c := cell (Int.mul_pos h.pos p) x
  have f := Int.ediv_mul_cancel (Int.dvd_trans (times ..) c.1)
  refine ⟨h,u,l,?_⟩
  unfold divide
  dsimp only
  rw [f]
  exact c

/-- Inputs use 1/R. The trial quotient t also uses 1/R. TwoProd,
DWTimesFP1, the correction and outputs use 1/R². Exact TwoProd
is the assumption of section 2, including for the low product word. -/
structure Trace where
  t : Int
  c : Int
  e : Int
  v : Int
  s : Int
  f : Int
  h : Int
  l : Int
  pi : Int
  d : Int
  delta : Int
  g : Int
  z : Int
  w : Int
  deriving Repr, BEq

def run (one : Bool) (N R x a y b : Int) : Trace :=
  let t := divide N (x*R) y
  let c := rn N (y*t)
  let e := y*t-c
  let v := rn N (b*t)
  let sf := fast N c v
  let hl := fast N sf.1 (rn N (sf.2+e))
  let pi := rn N (x*R-hl.1)
  let pi2 := x*R-hl.1-pi
  let d := if one then rn N (rn N (pi2-hl.2)+a*R) else rn N (a*R-hl.2)
  let delta := rn N (pi+d)
  let g := divide N (delta*R) y
  let zw := fast N (t*R) g
  ⟨t,c,e,v,sf.1,sf.2,hl.1,hl.2,pi,d,delta,g,zw.1,zw.2⟩

def errorNumerator (R x a y b : Int) (q : Trace) :=
  mag ((q.z+q.w)*(y+b) - (x+a)*(R*R))

def valid (N x a : Int) := Word N x ∧ Word N a ∧ rn N (x+a) = x

def Fine (N R x a y b : Int) : Prop :=
  let q := run false N R x a y b
  N*y ≤ x*R ∧ (q.delta=0 ∨ N*y ≤ mag (q.delta*R))

def Upper : Prop :=
  ∀ p k : Nat, 4 ≤ p →
  let N := radix p
  let R := N*N*radix k
  ∀ x a y b : Int, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
    valid N x a → valid N y b → Fine N R x a y b →
    let q := run false N R x a y b
    run true N R x a y b = q ∧
    2*N*N*errorNumerator R x a y b q < 17*(x+a)*(R*R)

theorem same {N R x a y b : Int} (n : Prec N)
    (exactDiff : let q := run false N R x a y b
                 q.pi = x*R-q.h) :
    run true N R x a y b = run false N R x a y b := by
  let q := run false N R x a y b
  have hl : Word N q.l := rounded n _
  have h : x*R-q.h-q.pi = 0 := by change q.pi = x*R-q.h at exactDiff; omega
  have d : rn N (rn N (x*R-q.h-q.pi-q.l)+a*R) = rn N (a*R-q.l) := by
    rw [h,Int.zero_sub,hl.neg.fix n,show -q.l+a*R=a*R-q.l by omega]
  unfold q at d
  unfold run at d ⊢
  dsimp only at d ⊢
  simp only [d,ite_self]

/-- Equation (4), multiplied by R³. t is in the coarser scale. -/
theorem five {R x a y b : Int} (q : Trace) (pi : q.pi=x*R-q.h)
    (out : q.z+q.w=q.t*R+q.g) :
    (q.z+q.w)*(y+b)-(x+a)*(R*R) =
      (q.t*(y+b)-q.h-q.l)*R + (q.d-a*R+q.l)*R +
      (q.delta-q.pi-q.d)*R + (y*q.g-q.delta*R) + b*q.g := by
  rw [out,pi]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm]
  omega

#print axioms divide_cell
#print axioms same
#print axioms five
end Division
