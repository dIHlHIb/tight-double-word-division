import Limit
namespace Division.Odd
open Binary
set_option maxHeartbeats 900000
variable (d : Int)

-- At p = 2k+3, set d = 2^k. The correction is just below
-- the midpoint U+2. This family uses i=d and j=2d+1.
def size := 8*(d*d)
def unit := size d*size d
def highX := unit d+(6*d+4)*size d
def lowX := size d-4*d+14
def highY := unit d+(4*d+2)*size d
def lowY := size d-6*d-1
def trialQ := unit d+2*d*size d
def corrQ := 3*size d-24*d+12

theorem parameters :
    family (size d) d (2*d+1) (6*d+1) (4*d-14) =
      (highX d,lowX d,highY d,-lowY d) := by
  simp only [family,highX,highY,lowX,lowY,unit,
    show 2*(d+(2*d+1)+1)=6*d+4 by omega,show 2*(2*d+1)=4*d+2 by omega]
  simp only [Prod.mk.injEq, true_and]; exact ⟨by omega,by omega⟩

theorem cells (h : 128 ≤ d) (div : 8 ∣ d) :
    Cells (size d) (unit d) (highX d) (lowX d) (highY d) (lowY d) (trialQ d)
      (size d-4*d) (size d-4*d-3) (2*size d-8*d-4) (8*d+4)
      (3*size d-12*d+8) (corrQ d) := by
  have a : 0 < d := by omega
  have b := Int.mul_pos a a
  have c := Int.mul_pos a b
  have f := Int.mul_pos a c
  have g := Int.mul_pos a f
  have grow {x : Int} (p : 0 < x) : 128*x ≤ d*x :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
  have h₁ := grow a; have h₂ := grow b; have h₃ := grow c
  have h₄ := grow f; have h₅ := grow g
  have dn : 8 ∣ size d := Int.dvd_trans div (Int.dvd_trans (times d d) (times ..))
  have grid (m : Int) (hm : 2 ∣ m) : 2*size d ∣ unit d+m*size d :=
    Int.dvd_add (mult (Int.dvd_trans (by decide : (2:Int) ∣ 8) dn) _) (mult hm _)
  have even : 2 ∣ size d := Int.dvd_trans (by decide : (2:Int) ∣ 8) dn
  have hs : 256 ≤ size d ∧ 128*d ≤ size d := by unfold size; omega
  have step := Int.mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ size d by omega)
  rw [Int.mul_assoc] at step
  have step' := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ size d by omega)
  have hU : 4 ∣ corrQ d := by unfold corrQ; omega
  refine ⟨rfl,by omega,?_,?_,?_,?_,?_,?_,?_,
    grid _ (by omega),grid _ (by omega),grid _ (by omega),by unfold lowX lowY; omega,
    ⟨by omega,by omega,?_⟩,⟨by omega,by omega,?_,?_⟩,by omega,by unfold lowX; omega,
    by unfold lowX; omega,⟨by unfold corrQ; omega,by unfold corrQ; omega,hU,?_,?_⟩⟩
  all_goals
    simp only [highX,highY,lowY,trialQ,corrQ,unit,size,Int.add_mul,Int.mul_add,Int.sub_mul,
      Int.mul_sub,Int.mul_assoc,Int.mul_left_comm d 2,Int.mul_left_comm d 3,
      Int.mul_left_comm d 4,Int.mul_left_comm d 6,Int.mul_left_comm d 8,
      Int.mul_left_comm d 12,Int.mul_left_comm d 24,Int.mul_one,Int.one_mul,
      Int.mul_comm d 2,Int.mul_comm d 3,Int.mul_comm d 4,Int.mul_comm d 6,
      Int.mul_comm d 8,Int.mul_comm d 12,Int.mul_comm d 24]
    omega

def X := highX d + lowX d
def difference := X d*unit d - (trialQ d+corrQ d)*(highY d + -lowY d)

-- The gap in the coefficient is less than 32/d.
theorem gap (h : 128 ≤ d) :
    d*(17*X d-2*difference d) < 64*X d := by
  have a : 0 < d := by omega
  have b := Int.mul_pos a a
  have c := Int.mul_pos a b
  have f := Int.mul_pos a c
  have grow {x : Int} (p : 0 < x) : 128*x ≤ d*x :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
  have h₁ := grow a; have h₂ := grow b; have h₃ := grow c
  rw [show difference d = X d*unit d - (trialQ d+corrQ d)*(highY d-lowY d) by
    unfold difference; rfl]
  simp only [X,highX,lowX,highY,lowY,trialQ,corrQ,unit,size,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm d 2,Int.mul_left_comm d 3,
    Int.mul_left_comm d 4,Int.mul_left_comm d 6,Int.mul_left_comm d 17,Int.mul_left_comm d 24,
    Int.mul_left_comm d 8,Int.mul_left_comm d 12,Int.mul_left_comm d 14,
    Int.mul_one,Int.one_mul,Int.mul_comm d 2,Int.mul_comm d 3,Int.mul_comm d 4,
    Int.mul_comm d 6,Int.mul_comm d 8,Int.mul_comm d 12,Int.mul_comm d 14]
  omega

#print axioms cells
#print axioms gap
end Division.Odd
