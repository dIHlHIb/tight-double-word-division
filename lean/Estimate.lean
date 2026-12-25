import Last
open Binary
namespace Division
set_option linter.unusedVariables false
def costP (R y b : Int) (q : Trace) := mag (q.t*(y+b)-q.h-q.l)
def costF (R a : Int) (q : Trace) := costs (a*R) q.l q.pi q.d q.delta
def costH (R y : Int) (q : Trace) := mag (y*q.g-q.delta*R)

def Safe (G R x a y b : Int) (q : Trace) :=
  2*errorNumerator R x a y b q < 17*(x+a)*(G*G)

def Margin (G R X y i j k : Int) :=
  i*R*y + 2*j*y*(y+G) + k*R < 17*X*y

variable {N T G R O x y a b i j k : Int} {q : Trace}

theorem scaleSum {m n : Int} (nn : 0 ≤ R) (h : m ≤ n) : m*R ≤ n*R :=
  Int.mul_le_mul_of_nonneg_right h nn

theorem budget (gr : 0 ≤ G) (r : 0 ≤ R) (p : 0 < y) (bb : mag b ≤ G)
    (pi : q.pi=x*R-q.h) (o : q.z+q.w=q.t*R+q.g) :
    errorNumerator R x a y b q ≤
      (costP R y b q+costF R a q)*R+costH R y q+G*mag q.g := by
  have m : mag (b*q.g) ≤ G*mag q.g := by
    have a := rng bb
    by_cases h : 0 ≤ q.g
    · rw [magMul b h,posmag h]; exact scaleSum h bb
    · have v := scaleSum (show 0 ≤ -q.g by omega) bb
      rw [←magMul b (by omega : 0 ≤ -q.g),Int.mul_neg,Int.mul_neg] at v
      rw [show mag q.g= -q.g by unfold mag; omega,Int.mul_neg]
      have := bounds (-(b*q.g)); unfold mag; omega
  unfold errorNumerator costP costF costs costH
  rw [five q pi o,Int.add_mul (mag _) _ R,Int.add_mul (mag _) _ R,←magMul _ r,←magMul _ r,←magMul _ r]
  have := rng m
  have i := bounds ((q.t*(y+b)-q.h-q.l)*R)
  have j := bounds ((q.d-a*R+q.l)*R)
  have k := bounds ((q.delta-q.pi-q.d)*R)
  have l := bounds (y*q.g-q.delta*R)
  apply show ∀ u v : Int, -v ≤ u → u ≤ v → mag u ≤ v from
    by intro u v f h; unfold mag; omega
  all_goals omega

theorem criterion (gr : 0 < G) (r : 0 < R) (p : 0 < y) (bb : mag b ≤ G)
    (pi : q.pi=x*R-q.h) (o : q.z+q.w=q.t*R+q.g)
    (pc : 2*(costP R y b q+costF R a q) ≤ i*(G*G))
    (hc : costH R y q ≤ j*y*(G*G)) (dc : 2*mag q.delta ≤ k*G)
    (margin : Margin G R (x+a) y i j k) : Safe G R x a y b q := by
  have rr := Int.le_of_lt r
  have yy := Int.le_of_lt p
  have gg := Int.le_of_lt gr
  have l := budget (a:=a) gg rr p bb pi o
  have gj : mag q.g*y ≤ mag q.delta*R + costH R y q := by
    rw [←magMul _ yy,Int.mul_comm q.g y, ←magMul _ rr]
    unfold costH; have := bounds (q.delta*R); have := bounds (y*q.g-q.delta*R)
    have := bounds (y*q.g); omega
  have b1 := scaleSum yy l
  have b2 := scaleSum yy (scaleSum rr pc)
  have b3 := scaleSum yy hc
  have b4 := scaleSum gg hc
  have b5 := scaleSum gg gj
  have b6 := scaleSum gg (scaleSum rr dc)
  unfold Margin at margin
  have b7 := Int.mul_lt_mul_of_pos_right margin (Int.mul_pos gr gr)
  unfold Safe
  apply Int.lt_of_mul_lt_mul_right _ yy
  clear l gj margin pc hc dc
  (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)

theorem conclude (s : Scale N T G R O) (xl : R ≤ x) (a0 : mag a ≤ G)
    (h : Safe G R x a y b q) :
    2*N*N*errorNumerator R x a y b q < 17*(x+a)*(R*R) := by
  unfold Safe at h
  have f := Int.mul_lt_mul_of_pos_right h (Int.mul_pos s.n.pos s.n.pos)
  have m : (G*G)*(N*N) = R*R := by
    rw [←s.gu]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [Int.mul_assoc (17*(x+a)),m] at f
  (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
#print axioms criterion
end Division
