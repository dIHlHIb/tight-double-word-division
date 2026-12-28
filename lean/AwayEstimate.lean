import AwayFacts
namespace Division.Away
open Binary
variable {N T G R O x a y b i j k : Int} {q : Trace}

theorem Details.ok (f : Details N T G R O x a y b q)
    (pc : 2*total R a y b q*R ≤ i*(G*G))
    (hc : 2*costH R y q ≤ j*(G*G)) (dc : 2*mag q.delta ≤ k*G)
    (m : Short.Enough false G R (x+a) y i j k) : Short.Good false G R x a y b q := by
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
  unfold Short.Enough at m
  have b7 := Int.mul_lt_mul_of_pos_right m (Int.mul_pos g g)
  unfold Short.Good
  apply Int.lt_of_mul_lt_mul_right _ yy
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc G,Int.mul_comm G (mag q.g*y)] at b1
  rw [Int.mul_assoc 2,Int.mul_assoc 2,Int.mul_right_comm i] at b2
  rw [Int.mul_assoc 2,Int.mul_right_comm j] at b3 b4
  rw [Int.add_mul] at b5
  rw [Int.mul_assoc 2,Int.mul_assoc 2,Int.mul_right_comm k,Int.mul_assoc (k*R)] at b6
  rw [Int.mul_add j,Int.add_mul,Int.add_mul,Int.add_mul] at b7
  rw [Int.mul_assoc 2,Int.mul_right_comm (2*Short.K false*(x+a))]
  omega

theorem Details.delta (f : Details N T G R O x a y b q) :
    2*mag q.delta ≤ 2*mag (x*R-y*q.t)+2*mag a*R+2*G*q.t+2*total R a y b q := by
  have p := f.pi
  have b' := (trialLow f.s f.tr f.j).1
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

theorem interior (g : 0 < G) (r : 0 < R) (l : R ≤ y) (u : 2*y ≤ 3*R) (a : R+G ≤ x) :
    Short.Enough false G R x y (8*R) (4*y) (6*R) := by
  have h : 8*R+10*R+4*G < 18*x := by omega
  have m := Int.mul_lt_mul_of_pos_right h (show 0 < y by omega)
  have z := Int.mul_nonneg (show 0 ≤ 3*R-2*y by omega) (show 0 ≤ y-R by omega)
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 10,Int.mul_right_comm 4,Int.mul_assoc 4] at m
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_assoc 3,Int.mul_assoc 3,
    Int.mul_assoc 2,Int.mul_assoc 2,Int.mul_comm y R] at z
  change 8*R*y + 4*y*(y+G) + 6*R*R < 18*x*y
  rw [Int.mul_add (4*y),Int.mul_assoc 4,Int.mul_assoc 4,Int.mul_assoc 6]; omega

theorem boundary (g : 0 < G) (n : 16*G ≤ R) (l : R ≤ y) (u : 4*y ≤ 5*R) (a : R ≤ x) :
    Short.Enough false G R x y (8*R) (4*y) (5*R) := by
  have h : 8*R+9*R+4*G < 18*x := by omega
  have m := Int.mul_lt_mul_of_pos_right h (show 0 < y by omega)
  have z := Int.mul_nonneg (show 0 ≤ 5*R-4*y by omega) (show 0 ≤ y-R by omega)
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 9,Int.mul_right_comm 4,Int.mul_assoc 4] at m
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_assoc 5,Int.mul_assoc 5,
    Int.mul_assoc 4,Int.mul_assoc 4,Int.mul_comm y R] at z
  change 8*R*y + 4*y*(y+G) + 5*R*R < 18*x*y
  rw [Int.mul_add (4*y),Int.mul_assoc 4,Int.mul_assoc 4,Int.mul_assoc 5]; omega

theorem Details.pc (f : Details N T G R O x a y b q) :
    2*total R a y b q*R ≤ 8*R*(G*G) := by
  have m := scaleSum (Int.le_of_lt f.s.pu.pos) f.joint
  rw [Int.mul_right_comm 4,Int.mul_assoc 4] at m
  rw [Int.mul_assoc 2,Int.mul_assoc 8]; omega

theorem Details.high (f : Details N T G R O x a y b q) :
    2*costH R y q ≤ 4*y*(G*G) := by
  have := f.hc; rw [Int.mul_assoc] at this; rw [Int.mul_assoc]; omega

#print axioms Details.ok
end Division.Away
