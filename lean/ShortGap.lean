import ShortTrace
namespace Division.Short
open Binary
variable {N R x a y B t E V F L D U : Int} {two : Bool}

def discrepancy (R x a y B t U : Int) := (x+a)*R-(t+U)*(y-B)

theorem Data.beats (c : Data two N R x a y B t E V F L D U)
    {p : Nat} (hp : 4 ≤ p) (eq : radix p = N)
    {A b d : Int} (pb : 0 < b) (lt : A < K two*b) (big : 32*b ≤ d)
    (gap : d*(K two*(x+a)-discrepancy R x a y B t U) < 32*(x+a)) :
    Beats two A b p x a y (-B) := by
  have n : Prec N := eq ▸ (scales p 0 (by omega)).n
  have f : Pow N := eq ▸ pow_radix p
  have np := n.pos
  have rp : 0 < R := by rw [c.scale]; exact Int.mul_pos np np
  have xl := c.xl; have xu := c.xu; have yl := c.yl; have yu := c.yu
  have low := c.low
  have xp : 0 < x+a := by omega
  obtain ⟨vx,vy,first,last,out⟩ := c.trace n f
  have th : A*(x+a) < b*discrepancy R x a y B t U := by
    have v := Int.mul_lt_mul_of_pos_left gap pb
    rw [Int.mul_left_comm b d,Int.mul_sub,← Int.mul_assoc b (K two),Int.mul_comm b (K two),
      ← Int.mul_assoc b 32,Int.mul_comm b 32] at v
    have u := Int.mul_le_mul_of_nonneg_right big (Int.le_of_lt xp)
    have m := Int.mul_le_mul_of_nonneg_right (show A+1 ≤ K two*b by omega) (Int.le_of_lt xp)
    rw [Int.add_mul,Int.one_mul] at m
    have := Int.lt_of_mul_lt_mul_left (show d*(K two*b*(x+a)-b*discrepancy R x a y B t U) < d*(x+a)
      by omega) (by omega : 0 ≤ d)
    omega
  let q := run two N R x a y (-B)
  have hr := c.scale
  simp only [Beats,eq,← hr]
  refine ⟨by omega,by omega,by omega,by omega,vx,vy,xp,by omega,first,last,?_⟩
  change A*((x+a)*(R*R)) < b*(R*mag ((q.z+q.w)*(y+ -B)-(x+a)*(R*R)))
  change q.z+q.w = _ at out
  rw [out,Int.mul_right_comm (t+U),← Int.mul_assoc (x+a),← Int.sub_mul,
    show (t+U)*(y+ -B)-(x+a)*R = -discrepancy R x a y B t U by unfold discrepancy; rw [show y+ -B = y-B by omega]; omega]
  have h := Int.mul_lt_mul_of_pos_right th (Int.mul_pos rp rp)
  have a1 := (bounds (-discrepancy R x a y B t U*R)).2.1
  rw [Int.neg_mul] at a1
  have a2 := Int.mul_le_mul_of_nonneg_left
    (show discrepancy R x a y B t U*R ≤ mag (-(discrepancy R x a y B t U*R)) by omega)
    (Int.le_of_lt (Int.mul_pos pb rp))
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_left_comm R (discrepancy R x a y B t U)] at a2
  rw [Int.mul_assoc A,Int.mul_assoc b] at h
  rw [Int.neg_mul,Int.mul_assoc (x+a)]
  exact Int.lt_of_lt_of_le h a2

#print axioms Data.beats
end Division.Short
