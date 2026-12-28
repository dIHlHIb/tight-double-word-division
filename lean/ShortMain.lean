import Uniform
import ShortUpper
import ShortSharp
namespace Division.Short
open Binary Units
set_option maxHeartbeats 950000
variable {N S R x a y b A B T V U : Int}
def compute (two : Bool) (N S R x a y b : Int) : Trace :=
  let t := signedDiv N (x*S) y
  let c := rn N (y*t)
  let e := y*t-c
  let r := combine two N e (b*t)
  let hl := fast N c r
  let pi := rn N (x*S-hl.1)
  let d := rn N (a*S-hl.2)
  let delta := rn N (pi+d)
  let g := signedDiv N (delta*R) y
  let zw := fast N (t*R) g
  ⟨t,c,e,r,hl.1,hl.2,hl.1,hl.2,pi,d,delta,g,zw.1,zw.2⟩

def model (two : Bool) : Model := ⟨K two,valid,compute two⟩

theorem positive (two : Bool) (yp : 0 < y) :
    compute two N R R x a y b = run two N R x a y b := by
  simp only [compute,run,signedDiv,if_neg (by omega : ¬y < 0)]

theorem lift (n : Prec N) (yp : 0 < y)
    (bp : Pow B) (tp : Pow T) (vp : Pow V) (inScale : A*U = B*T*S) (outScale : U = V*R)
    (two : Bool) (fine : N*mag y ≤ mag (x*S))
    (fine2 : let d := (compute two N S R x a y b).delta
             d = 0 ∨ N*mag y ≤ mag (d*R)) :
    compute two N U U (A*x) (A*a) (B*y) (B*b) = liftTrace B T V (compute two N S R x a y b) := by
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
  let q := compute two N S R x a y b
  have last : divide N (B*(T*V*(q.delta*R))) (B*y) = T*V*divide N (q.delta*R) y := by
    apply divide_mul n bp.pos (tp.mul vp) yp
    change q.delta = 0 ∨ N*mag y ≤ mag (q.delta*R) at fine2
    rw [posmag (Int.le_of_lt yp)] at fine2
    rcases fine2 with z|h
    · left; rw [z,Int.zero_mul]
    exact .inr h
  have sub (x y : Int) : B*T*x-B*T*y = B*T*(x-y) := (Int.mul_sub ..).symm
  have add (x y : Int) : B*T*x+B*T*y = B*T*(x+y) := (Int.mul_add ..).symm
  cases two <;>
    simp only [q,compute,combine,signedDiv,yy,if_false,if_true,Bool.false_eq_true] at last <;>
    simp only [combine,compute,liftTrace,signedDiv,yy,if_neg (by have := Int.mul_pos bp.pos yp; omega : ¬B*y < 0),if_false,if_true,Bool.false_eq_true,
      xt,first,scale,round_mul n (bp.mul tp),sub,add,fast_mul n (bp.mul tp),expand,last,shift,
      fast_mul n (tp.mul vp)]

theorem laws (two : Bool) : (model two).Laws := by
  refine ⟨by cases two <;> decide,valid_neg,valid_mul,?_,?_,?_,?_⟩
  · intro N S R x a y b n yp
    have off : ¬ y < 0 := by omega
    cases two <;>
      simp only [model,compute,combine,signedDiv,flipX,off,if_false,if_true,Bool.false_eq_true,
        Int.neg_mul,Int.mul_neg,divide_neg n yp,neg_diff,neg_sum,rn_neg n,fast_neg n]
  · intro N S R x a y b n yn
    simp only [model,compute,flipY,neg_y yn,Int.neg_mul,Int.mul_neg,Int.neg_neg,fast_neg n]
  · intro N S R x a y b A B T V U n yp bp tp vp u v en
    exact lift n yp bp tp vp u v two en.1 en.2
  · intro p k hp N R x a y b xl xu yl yu vx vy
    have yp := Int.lt_of_lt_of_le (((pow_radix p).mul (pow_radix p)).mul (pow_radix k)).pos yl
    simp only [model,positive two yp]
    exact allInputs two p k hp x a y b xl xu yl yu vx vy

theorem result (two : Bool) : (model two).Sharp := by
  refine ⟨(laws two).upper,fun A B _ pb lt => ?_⟩
  obtain ⟨P,w⟩ := sharp two A B pb lt
  refine ⟨P,fun p hp => ?_⟩
  obtain ⟨x,a,y,b,xl,_,yl,_,vx,vy,xp,_,first,last,beat⟩ := w p hp
  let N := radix p
  let R := N*N
  have pr : Pow R := (pow_radix p).mul (pow_radix p)
  have yp := Int.lt_of_lt_of_le pr.pos yl
  have xh := Int.lt_of_lt_of_le pr.pos xl
  refine ⟨R,R,x,a,y,b,pr,pr,by omega,by omega,vx,vy,?_,?_⟩
  · simp only [Model.Fine,model,positive two yp,posmag (Int.le_of_lt yp),
      posmag (Int.le_of_lt (Int.mul_pos xh pr.pos))]
    exact ⟨first,.inr last⟩
  · simp only [Model.Err,model,positive two yp,posmag (Int.le_of_lt xp)]
    exact beat

theorem fp2 : (model true).Sharp := result true
theorem fp3 : (model false).Sharp := result false
#print axioms fp2
#print axioms fp3
end Division.Short
