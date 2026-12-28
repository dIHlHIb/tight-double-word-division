import ShortFacts
namespace Division.Short
open Binary
variable {N T G R O x a y b i j k : Int} {two : Bool} {q : Trace}

def Good (two : Bool) (G R x a y b : Int) (q : Trace) :=
  2*errorNumerator R x a y b q < 2*K two*(x+a)*(G*G)

def Enough (two : Bool) (G R X y i j k : Int) :=
  i*y + j*(y+G) + k*R < 2*K two*X*y

theorem Details.ok (f : Details N T G R O x a y b two q)
    (pc : 2*total R a y b q*R ≤ i*(G*G))
    (hc : 2*costH R y q ≤ j*(G*G)) (dc : 2*mag q.delta ≤ k*G)
    (m : Enough two G R (x+a) y i j k) : Good two G R x a y b q := by
  have r := f.s.pu.pos; have g := f.s.pg.pos
  have p := Int.lt_of_lt_of_le r f.j.lo
  have rr := Int.le_of_lt r; have yy := Int.le_of_lt p; have gg := Int.le_of_lt g
  have l := budget (a:=a) gg rr p f.j.low f.pi f.out
  change errorNumerator R x a y b q ≤ total R a y b q*R+costH R y q+G*mag q.g at l
  have gj : mag q.g*y ≤ mag q.delta*R + costH R y q := by
    rw [←magMul _ yy,Int.mul_comm q.g y, ←magMul _ rr]
    unfold costH; have := bounds (q.delta*R); have := bounds (y*q.g-q.delta*R)
    have := bounds (y*q.g); omega
  have b1 := scaleSum yy l
  have b2 := scaleSum yy pc
  have b3 := scaleSum yy hc
  have b4 := scaleSum gg hc
  have b5 := scaleSum gg gj
  have b6 := scaleSum gg (scaleSum rr dc)
  unfold Enough at m
  have b7 := Int.mul_lt_mul_of_pos_right m (Int.mul_pos g g)
  unfold Good
  apply Int.lt_of_mul_lt_mul_right _ yy
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc G,Int.mul_comm G (mag q.g*y)] at b1
  rw [Int.mul_assoc 2,Int.mul_assoc 2,Int.mul_right_comm i] at b2
  rw [Int.mul_assoc 2,Int.mul_right_comm j] at b3 b4
  rw [Int.add_mul] at b5
  rw [Int.mul_assoc 2,Int.mul_assoc 2,Int.mul_right_comm k,Int.mul_assoc (k*R)] at b6
  rw [Int.mul_add j,Int.add_mul,Int.add_mul,Int.add_mul] at b7
  rw [Int.mul_assoc 2,Int.mul_right_comm (2*K two*(x+a))]
  omega

theorem Details.delta (f : Details N T G R O x a y b two q) :
    2*mag q.delta ≤ 2*mag (x*R-y*q.t)+2*mag a*R+2*G*q.t+2*total R a y b q := by
  have p := f.pi
  have b' := (f.tr.low f.s f.j).1
  rw [Int.mul_assoc 2 (mag a),←magMul a (Int.le_of_lt f.s.pu.pos),Int.mul_assoc 2 G]
  unfold total costP costF costs
  rw [Int.mul_add q.t,Int.mul_comm q.t y,Int.mul_comm q.t b]
  have := bounds (y*q.t+b*q.t-q.h-q.l)
  have := bounds (q.d-a*R+q.l)
  have := bounds (q.delta-q.pi-q.d)
  have := bounds (x*R-y*q.t)
  have := bounds (b*q.t)
  have := bounds (a*R)
  have := bounds q.delta
  omega

theorem charge (r : 0 ≤ R) (two : Bool) (i m n : Int)
    (h : 2*total R a y b q ≤ m*(G*G)+n*smallCost two (G*G))
    (v : i=m*R+n*smallCost two R) :
    2*total R a y b q*R ≤ i*(G*G) := by
  have t := scaleSum r h
  rw [v,Int.add_mul,Int.mul_right_comm m,Int.mul_right_comm n]
  rw [Int.add_mul] at t
  cases two <;> simp only [smallCost,if_true,if_false,Bool.false_eq_true,Int.mul_zero,Int.zero_mul,
    Int.add_zero] at t ⊢
  · exact t
  · exact t

#print axioms Details.ok
end Division.Short
