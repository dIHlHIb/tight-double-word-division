import FamilyTrace
/-! The two shorter products, evaluated in the same integer units as DWTimesFP1.
The Boolean is true for two roundings of the low product (FP2), false for FP3. -/
namespace Division.Short
open Binary

def K (two : Bool) : Int := if two then 10 else 9

def combine (two : Bool) (N e bt : Int) :=
  rn N (e + if two then rn N bt else bt)

def run (two : Bool) (N R x a y b : Int) : Trace :=
  let t := divide N (x*R) y
  let c := rn N (y*t)
  let e := y*t-c
  let r := combine two N e (b*t)
  let hl := fast N c r
  let pi := rn N (x*R-hl.1)
  let d := rn N (a*R-hl.2)
  let delta := rn N (pi+d)
  let g := divide N (delta*R) y
  let zw := fast N (t*R) g
  ⟨t,c,e,r,hl.1,hl.2,hl.1,hl.2,pi,d,delta,g,zw.1,zw.2⟩

def Beats (two : Bool) (A B : Int) (p : Nat) (x a y b : Int) : Prop :=
  let N := radix p
  let R := N*N
  let q := run two N R x a y b
  R ≤ x ∧ x < 2*R ∧ R ≤ y ∧ y < 2*R ∧
    valid N x a ∧ valid N y b ∧ 0 < x+a ∧ 0 < y+b ∧
    N*y ≤ x*R ∧ N*y ≤ mag (q.delta*R) ∧
    A*((x+a)*(R*R)) < B*(N*N*errorNumerator R x a y b q)

def Sharp : Prop := ∀ (two : Bool) (A B : Int), 0 < B → A < K two*B →
  ∃ P, ∀ p : Nat, P ≤ p → ∃ x a y b, Beats two A B p x a y b

def Bound : Prop := ∀ (two : Bool) (p k : Nat), 4 ≤ p →
  let N := radix p
  let R := N*N*radix k
  ∀ x a y b, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
    valid N x a → valid N y b →
    let q := run two N R x a y b
    N*y ≤ x*R → (q.delta=0 ∨ N*y ≤ mag (q.delta*R)) →
    N*N*errorNumerator R x a y b q < K two*(x+a)*(R*R)
end Division.Short
