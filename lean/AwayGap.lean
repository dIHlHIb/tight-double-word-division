import AwayTrace
namespace Division.Away
open Binary
variable {N R x A y B t E V L H D : Int}

def discrepancy (R x A y B t N : Int) := (x-A)*R-(t-3*N)*(y+B)

theorem Data.beats (c : Data N R x A y B t E V L H D)
    {p : Nat} (hp : 4 ≤ p) (eq : radix p = N)
    {u b d : Int} (pb : 0 < b) (lt : u < 9*b) (big : 32*b ≤ d)
    (gap : d*(9*(x-A)-discrepancy R x A y B t N) < 32*(x-A)) :
    Beats u b p x (-A) y B := by
  have n : Prec N := eq ▸ (scales p 0 (by omega)).n
  have f : Pow N := eq ▸ pow_radix p
  have np := n.pos
  have rp : 0 < R := by rw [c.scale]; exact Int.mul_pos np np
  have xl := c.xl; have xu := c.xu; have yl := c.yl; have yu := c.yu
  have low := c.low
  have xp : 0 < x-A := by omega
  obtain ⟨vx,vy,first,last,out⟩ := c.trace n f
  have th : u*(x-A) < b*discrepancy R x A y B t N := by
    have v := Int.mul_lt_mul_of_pos_left gap pb
    rw [Int.mul_left_comm b d,Int.mul_sub,← Int.mul_assoc b (9),Int.mul_comm b (9),
      ← Int.mul_assoc b 32,Int.mul_comm b 32] at v
    have bigx := Int.mul_le_mul_of_nonneg_right big (Int.le_of_lt xp)
    have m := Int.mul_le_mul_of_nonneg_right (show u+1 ≤ 9*b by omega) (Int.le_of_lt xp)
    rw [Int.add_mul,Int.one_mul] at m
    have := Int.lt_of_mul_lt_mul_left (show d*(9*b*(x-A)-b*discrepancy R x A y B t N) < d*(x-A)
      by omega) (by omega : 0 ≤ d)
    omega
  let q := run N R x (-A) y B
  have hr := c.scale
  simp only [Beats,eq,← hr,show x+ -A=x-A by omega]
  refine ⟨by omega,by omega,by omega,by omega,vx,vy,xp,by omega,first,last,?_⟩
  unfold errorNumerator
  rw [show x+ -A=x-A by omega]
  change u*((x-A)*(R*R)) < b*(R*mag ((q.z+q.w)*(y+B)-(x-A)*(R*R)))
  change q.z+q.w = _ at out
  rw [out,Int.mul_right_comm (t-3*N),← Int.mul_assoc (x-A),← Int.sub_mul,
    show (t-3*N)*(y+B)-(x-A)*R = -discrepancy R x A y B t N by unfold discrepancy; omega]
  have h := Int.mul_lt_mul_of_pos_right th (Int.mul_pos rp rp)
  have a1 := (bounds (-discrepancy R x A y B t N*R)).2.1
  rw [Int.neg_mul] at a1
  have a2 := Int.mul_le_mul_of_nonneg_left
    (show discrepancy R x A y B t N*R ≤ mag (-(discrepancy R x A y B t N*R)) by omega)
    (Int.le_of_lt (Int.mul_pos pb rp))
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_left_comm R (discrepancy R x A y B t N)] at a2
  rw [Int.mul_assoc u,Int.mul_assoc b] at h
  rw [Int.neg_mul,Int.mul_assoc (x-A)]
  exact Int.lt_of_lt_of_le h a2

#print axioms Data.beats
end Division.Away
