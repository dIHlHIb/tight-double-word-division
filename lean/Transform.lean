import Signs
/-! Transport every field of both algorithms to the positive input binades.
A and B scale the two inputs independently. T and V refine the two
quotient grids, so product fields change by B*T. -/
namespace Division.Units
open Binary
set_option maxHeartbeats 800000
variable {N S R x a y b A B T V U : Int}

def liftTrace (B T V : Int) (q : Trace) : Trace :=
  ⟨T*q.t,B*T*q.c,B*T*q.e,B*T*q.v,B*T*q.s,B*T*q.f,B*T*q.h,B*T*q.l,
    B*T*q.pi,B*T*q.d,B*T*q.delta,T*V*q.g,T*V*q.z,T*V*q.w⟩

theorem inject {q q' : Trace} (bp : Pow B) (tp : Pow T) (vp : Pow V)
    (eq : liftTrace B T V q = liftTrace B T V q') : q = q' := by
  have a := Int.ne_of_gt tp.pos
  have d := Int.ne_of_gt (bp.mul tp).pos
  have e := Int.ne_of_gt (tp.mul vp).pos
  cases q; cases q'
  simp only [liftTrace,Trace.mk.injEq] at eq ⊢
  rcases eq with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  exact ⟨Int.eq_of_mul_eq_mul_left a h1,Int.eq_of_mul_eq_mul_left d h2,Int.eq_of_mul_eq_mul_left d h3,
    Int.eq_of_mul_eq_mul_left d h4,Int.eq_of_mul_eq_mul_left d h5,Int.eq_of_mul_eq_mul_left d h6,
    Int.eq_of_mul_eq_mul_left d h7,Int.eq_of_mul_eq_mul_left d h8,Int.eq_of_mul_eq_mul_left d h9,
    Int.eq_of_mul_eq_mul_left d h10,Int.eq_of_mul_eq_mul_left d h11,Int.eq_of_mul_eq_mul_left e h12,
    Int.eq_of_mul_eq_mul_left e h13,Int.eq_of_mul_eq_mul_left e h14⟩

theorem lift (n : Prec N) (yp : 0 < y)
    (bp : Pow B) (tp : Pow T) (vp : Pow V) (inScale : A*U = B*T*S) (outScale : U = V*R)
    (one : Bool) (fine : N*mag y ≤ mag (x*S))
    (fine2 : let d := (compute one N S R x a y b).delta
             d = 0 ∨ N*mag y ≤ mag (d*R)) :
    run one N U (A*x) (A*a) (B*y) (B*b) = liftTrace B T V (compute one N S R x a y b) := by
  have yy : ¬ y < 0 := by omega
  have xt (z : Int) : A*z*U = B*T*(z*S) := by
    rw [Int.mul_right_comm,inScale]; ac_rfl
  have scale (z q : Int) : B*z*(T*q) = B*T*(z*q) := by ac_rfl
  have expand (z : Int) : B*T*z*U = B*(T*V*(z*R)) := by rw [outScale]; ac_rfl
  have shift (z : Int) : T*z*U = T*V*(z*R) := by rw [outScale]; ac_rfl
  have first : divide N (B*T*(x*S)) (B*y) = T*divide N (x*S) y := by
    rw [Int.mul_assoc B T]
    rw [posmag (Int.le_of_lt yp)] at fine
    exact divide_mul n bp.pos tp yp (.inr fine)
  let q := compute one N S R x a y b
  have last : divide N (B*(T*V*(q.delta*R))) (B*y) = T*V*divide N (q.delta*R) y := by
    apply divide_mul n bp.pos (tp.mul vp) yp
    change q.delta = 0 ∨ N*mag y ≤ mag (q.delta*R) at fine2
    rw [posmag (Int.le_of_lt yp)] at fine2
    rcases fine2 with z|h
    · left; rw [z,Int.zero_mul]
    exact .inr h
  have sub (x y : Int) : B*T*x-B*T*y = B*T*(x-y) := (Int.mul_sub ..).symm
  have add (x y : Int) : B*T*x+B*T*y = B*T*(x+y) := (Int.mul_add ..).symm
  cases one <;>
    simp only [q,compute,signedDiv,yy,if_false,if_true,Bool.false_eq_true] at last <;>
    simp only [run,compute,liftTrace,signedDiv,yy,if_false,if_true,Bool.false_eq_true,
      xt,first,scale,round_mul n (bp.mul tp),sub,add,fast_mul n (bp.mul tp),expand,last,shift,
      fast_mul n (tp.mul vp)]

/-- Error comparison after cancelling the common positive factor B*T*V. -/
theorem transport (sr : 0 ≤ S*R) (bp : Pow B) (tp : Pow T) (vp : Pow V)
    (inScale : A*U = B*T*S) (outScale : U = V*R)
    (q : Trace)
    (h : 2*N*N*errorNumerator U (A*x) (A*a) (B*y) (B*b) (liftTrace B T V q)
      < 17*(A*x+A*a)*(U*U)) :
    2*N*N*mag ((q.z+q.w)*(y+b)-(x+a)*(S*R)) < 17*mag (x+a)*(S*R) := by
  have pos := ((bp.mul tp).mul vp).pos
  have num : (A*x+A*a)*(U*U) = B*T*V*((x+a)*(S*R)) := by
    rw [← Int.mul_add,← Int.mul_assoc,Int.mul_right_comm A,inScale,outScale]; ac_rfl
  have out : (T*V*q.z+T*V*q.w)*(B*y+B*b) = B*T*V*((q.z+q.w)*(y+b)) := by
    rw [← Int.mul_add,← Int.mul_add]; ac_rfl
  simp only [errorNumerator,liftTrace] at h
  rw [out,num,← Int.mul_sub,mag_left pos,Int.mul_left_comm (2*N*N),Int.mul_assoc 17,
    num,Int.mul_left_comm 17] at h
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt pos)
  exact Int.lt_of_lt_of_le h (Int.mul_le_mul_of_nonneg_left
    (by
      rw [Int.mul_assoc 17 (mag (x+a))]
      exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right (bounds _).2.2.1 sr) (by omega))
    (Int.le_of_lt pos))

#print axioms lift
#print axioms transport
end Division.Units
