import Rescale
namespace Division.Units
open Binary
variable {N S R x a y b : Int}

def flipX (q : Trace) : Trace :=
  ⟨-q.t,-q.c,-q.e,-q.v,-q.s,-q.f,-q.h,-q.l,-q.pi,-q.d,-q.delta,-q.g,-q.z,-q.w⟩
def flipY (q : Trace) : Trace :=
  ⟨-q.t,q.c,q.e,q.v,q.s,q.f,q.h,q.l,q.pi,q.d,q.delta,-q.g,-q.z,-q.w⟩

theorem neg_sum (x y : Int) : -x + -y = -(x+y) := by omega
theorem neg_diff (x y : Int) : -x - -y = -(x-y) := by omega
theorem mag_neg (x : Int) : mag (-x) = mag x := by unfold mag; omega

theorem flip_x (n : Prec N) (yp : 0 < y) (one : Bool) :
    compute one N S R (-x) (-a) y b = flipX (compute one N S R x a y b) := by
  have off : ¬ y < 0 := by omega
  cases one <;>
    simp only [compute,signedDiv,flipX,off,if_false,if_true,Bool.false_eq_true,
      Int.neg_mul,Int.mul_neg,divide_neg n yp,neg_diff,neg_sum,rn_neg n,fast_neg n]

theorem neg_y (yn : y ≠ 0) (x : Int) : signedDiv N x (-y) = -signedDiv N x y := by
  unfold signedDiv
  by_cases yp : 0 < y
  · rw [if_pos (by omega : -y < 0),if_neg (by omega : ¬y < 0),Int.neg_neg]
  rw [if_neg (by omega : ¬-y < 0),if_pos (by omega : y < 0),Int.neg_neg]

theorem flip_y (n : Prec N) (yn : y ≠ 0) (one : Bool) :
    compute one N S R x a (-y) (-b) = flipY (compute one N S R x a y b) := by
  simp only [compute,flipY,neg_y yn,Int.neg_mul,Int.mul_neg,Int.neg_neg,fast_neg n]

theorem valid_neg (n : Prec N) (v : valid N x a) : valid N (-x) (-a) := by
  refine ⟨v.1.neg,v.2.1.neg,?_⟩
  rw [neg_sum,rn_neg n,v.2.2]

theorem change_x (n : Prec N) (yp : 0 < y) (fine : Enough N S R x a y b)
    (h : Enough N S R (-x) (-a) y b → Correct N S R (-x) (-a) y b) :
    Correct N S R x a y b := by
  have f : Enough N S R (-x) (-a) y b := by
    simpa only [Enough,flip_x n yp,flipX,Int.neg_mul,mag_neg,Int.neg_eq_zero] using fine
  have g := h f
  simp only [Correct,flip_x n yp] at g
  constructor
  · have inv (q : Trace) : flipX (flipX q) = q := by simp [flipX]
    exact (inv _).symm.trans ((congrArg flipX g.1).trans (inv _))
  · simpa only [flipX,neg_sum,Int.neg_mul,neg_diff,mag_neg] using g.2

theorem change_y (n : Prec N) (yn : y ≠ 0) (fine : Enough N S R x a y b)
    (h : Enough N S R x a (-y) (-b) → Correct N S R x a (-y) (-b)) :
    Correct N S R x a y b := by
  have f : Enough N S R x a (-y) (-b) := by
    simpa only [Enough,flip_y n yn,flipY,mag_neg] using fine
  have g := h f
  simp only [Correct,flip_y n yn] at g
  constructor
  · have inv (q : Trace) : flipY (flipY q) = q := by simp [flipY]
    exact (inv _).symm.trans ((congrArg flipY g.1).trans (inv _))
  · simpa only [flipY,neg_sum,Int.neg_mul,Int.mul_neg,Int.neg_neg] using g.2

#print axioms change_x
#print axioms change_y
end Division.Units
