import FamilyTrace
/-! Nearest with ties away from zero. The grid is unchanged, and the
midpoint decision takes the endpoint of larger magnitude. -/
namespace Division.Away
open Binary

def round (d x : Int) :=
  if 2*mag (x-quant d x) = d then (if x < 0 then x-d/2 else x+d/2) else quant d x

def near (N x : Int) := round (step N (mag x)) x
def div (N x y : Int) := round (step (N*y) (mag x)*y) x / y
def pair (N x y : Int) :=
  let h := near N (x+y)
  (h,near N (y-near N (h-x)))

def valid (N x a : Int) := Word N x ∧ Word N a ∧ near N (x+a) = x

def run (N R x a y b : Int) : Trace :=
  let t := div N (x*R) y
  let c := near N (y*t)
  let e := y*t-c
  let v := near N (b*t)
  let sf := pair N c v
  let hl := pair N sf.1 (near N (sf.2+e))
  let pi := near N (x*R-hl.1)
  let d := near N (a*R-hl.2)
  let delta := near N (pi+d)
  let g := div N (delta*R) y
  let zw := pair N (t*R) g
  ⟨t,c,e,v,sf.1,sf.2,hl.1,hl.2,pi,d,delta,g,zw.1,zw.2⟩

def Beats (A B : Int) (p : Nat) (x a y b : Int) : Prop :=
  let N := radix p
  let R := N*N
  let q := run N R x a y b
  R ≤ x ∧ x < 2*R ∧ R ≤ y ∧ y < 2*R ∧
    valid N x a ∧ valid N y b ∧ 0 < x+a ∧ 0 < y+b ∧
    N*y ≤ x*R ∧ N*y ≤ mag (q.delta*R) ∧
    A*((x+a)*(R*R)) < B*(N*N*errorNumerator R x a y b q)

def Sharp : Prop := ∀ A B : Int, 0 < B → A < 9*B →
  ∃ P, ∀ p : Nat, P ≤ p → ∃ x a y b, Beats A B p x a y b

def Bound : Prop := ∀ (p k : Nat), 4 ≤ p →
  let N := radix p
  let R := N*N*radix k
  ∀ x a y b, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
    valid N x a → valid N y b →
    let q := run N R x a y b
    N*y ≤ x*R → (q.delta=0 ∨ N*y ≤ mag (q.delta*R)) →
    N*N*errorNumerator R x a y b q < 9*(x+a)*(R*R)

variable {N x y d z : Int}

theorem strict (p : 0 < d) (dz : d ∣ z) (h : 2*mag (x-z) < d) : round d x = z := by
  have e := (cell p x).unique p ⟨dz,Or.inl h⟩
  unfold round
  rw [e,if_neg (by omega : ¬2*mag (x-z) = d)]

theorem midpoint (p : 0 < d) (dz : d ∣ z)
    (h : (x < 0 ∧ 2*(x-z) = d) ∨ (0 ≤ x ∧ 2*(z-x) = d)) :
    round d x = z := by
  have c := cell p x
  have dvd := Int.dvd_sub dz c.1
  have dist := bounds (x-quant d x)
  have a : 2*mag (x-quant d x) ≤ d := by have := c.2; omega
  have tie : 2*mag (x-quant d x) = d := by
    apply Classical.byContradiction
    intro no
    have := small dvd (by omega) (by omega)
    omega
  unfold round
  rw [if_pos tie]
  split <;> omega

theorem fix (n : Prec N) (w : Word N x) : near N x = x := by
  obtain ⟨p,_,_,c⟩ := spec n x
  rw [w.fix n] at c
  exact strict p.pos c.1 (by have := p.pos; rw [Int.sub_self,show mag 0 = 0 from rfl]; omega)

theorem bin (n : Prec N) (p : Pow d) {h : Int} (grid : N*d = h)
    (lo : h ≤ 2*mag x) (hi : mag x < h) (dz : d ∣ z)
    (e : -d < 2*(x-z) ∧ 2*(x-z) < d) : near N x = z := by
  unfold near
  rw [← grid] at lo hi
  rw [gapDiv n.pos p lo hi]
  exact strict p.pos dz (by unfold mag; omega)

theorem tie (n : Prec N) (p : Pow d) {h : Int} (grid : N*d = h)
    (lo : h ≤ 2*mag x) (hi : mag x < h) (dz : d ∣ z)
    (e : (x < 0 ∧ 2*(x-z) = d) ∨ (0 ≤ x ∧ 2*(z-x) = d)) : near N x = z := by
  unfold near
  rw [← grid] at lo hi
  rw [gapDiv n.pos p lo hi]
  exact midpoint p.pos dz e

theorem quotient (n : Prec N) (yp : 0 < y) (p : Pow d) (dz : d ∣ z)
    (lo : N*d*y ≤ 2*mag x) (hi : mag x < N*d*y)
    (e : -(d*y) < 2*(x-z*y) ∧ 2*(x-z*y) < d*y) :
    div N x y = z := by
  rw [Int.mul_right_comm] at lo hi
  unfold div
  rw [gapDiv (Int.mul_pos n.pos yp) p lo hi,
    strict (Int.mul_pos p.pos yp) (factor dz) (by unfold mag; omega)]
  exact Int.mul_ediv_cancel _ (Int.ne_of_gt yp)

#print axioms midpoint
#print axioms quotient
end Division.Away
