import AwayScale
import AwaySharp
namespace Division.Away
open Binary
open Division.Units (flipX flipY neg_sum neg_diff liftTrace)
set_option maxHeartbeats 950000
variable {N S R x a y b A B T V U : Int}
def signedDiv (N x y : Int) := if y < 0 then -div N x (-y) else div N x y

theorem neg_y (yn : y ≠ 0) (x : Int) : signedDiv N x (-y) = -signedDiv N x y := by
  unfold signedDiv
  by_cases yp : 0 < y
  · rw [if_pos (by omega : -y < 0),if_neg (by omega : ¬y < 0),Int.neg_neg]
  rw [if_neg (by omega : ¬-y < 0),if_pos (by omega : y < 0),Int.neg_neg]

theorem valid_neg (n : Prec N) (v : valid N x a) : valid N (-x) (-a) := by
  refine ⟨v.1.neg,v.2.1.neg,?_⟩
  rw [neg_sum,near_neg n,v.2.2]

def compute (N S R x a y b : Int) : Trace :=
  let t := signedDiv N (x*S) y
  let c := near N (y*t)
  let e := y*t-c
  let v := near N (b*t)
  let sf := pair N c v
  let hl := pair N sf.1 (near N (sf.2+e))
  let pi := near N (x*S-hl.1)
  let d := near N (a*S-hl.2)
  let delta := near N (pi+d)
  let g := signedDiv N (delta*R) y
  let zw := pair N (t*R) g
  ⟨t,c,e,v,sf.1,sf.2,hl.1,hl.2,pi,d,delta,g,zw.1,zw.2⟩

def model : Model := ⟨9,valid,compute⟩

theorem positive (yp : 0 < y) :
    compute N R R x a y b = run N R x a y b := by
  simp only [compute,run,signedDiv,if_neg (by omega : ¬y < 0)]

theorem lift (n : Prec N) (yp : 0 < y)
    (bp : Pow B) (tp : Pow T) (vp : Pow V) (inScale : A*U = B*T*S) (outScale : U = V*R)
    (fine : N*mag y ≤ mag (x*S))
    (fine2 : let d := (compute N S R x a y b).delta
             d = 0 ∨ N*mag y ≤ mag (d*R)) :
    compute N U U (A*x) (A*a) (B*y) (B*b) = liftTrace B T V (compute N S R x a y b) := by
  have yy : ¬ y < 0 := by omega
  have xt (z : Int) : A*z*U = B*T*(z*S) := by
    rw [Int.mul_right_comm,inScale]; ac_rfl
  have scale (z q : Int) : B*z*(T*q) = B*T*(z*q) := by ac_rfl
  have expand (z : Int) : B*T*z*U = B*(T*V*(z*R)) := by rw [outScale]; ac_rfl
  have shift (z : Int) : T*z*U = T*V*(z*R) := by rw [outScale]; ac_rfl
  have first : div N (B*T*(x*S)) (B*y) = T*div N (x*S) y := by
    rw [Int.mul_assoc B T]
    rw [posmag (Int.le_of_lt yp)] at fine
    exact div_mul n bp.pos tp yp (.inr fine)
  let q := compute N S R x a y b
  have last : div N (B*(T*V*(q.delta*R))) (B*y) = T*V*div N (q.delta*R) y := by
    apply div_mul n bp.pos (tp.mul vp) yp
    change q.delta = 0 ∨ N*mag y ≤ mag (q.delta*R) at fine2
    rw [posmag (Int.le_of_lt yp)] at fine2
    rcases fine2 with z|h
    · left; rw [z,Int.zero_mul]
    exact .inr h
  have sub (x y : Int) : B*T*x-B*T*y = B*T*(x-y) := (Int.mul_sub ..).symm
  have add (x y : Int) : B*T*x+B*T*y = B*T*(x+y) := (Int.mul_add ..).symm
  simp only [q,compute,signedDiv,yy,if_false,if_true,Bool.false_eq_true] at last <;>
    simp only [compute,liftTrace,signedDiv,yy,if_neg (by have := Int.mul_pos bp.pos yp; omega : ¬B*y < 0),if_false,if_true,Bool.false_eq_true,
      xt,first,scale,round_mul n (bp.mul tp),sub,add,pair_mul n (bp.mul tp),expand,last,shift,
      pair_mul n (tp.mul vp)]

theorem laws : model.Laws := by
  refine ⟨by decide,valid_neg,valid_mul,?_,?_,?_,?_⟩
  · intro N S R x a y b n yp
    have off : ¬ y < 0 := by omega
    simp only [model,compute,signedDiv,flipX,off,if_false,if_true,Bool.false_eq_true,
        Int.neg_mul,Int.mul_neg,div_neg n yp,neg_diff,neg_sum,near_neg n,pair_neg n]
  · intro N S R x a y b n yn
    simp only [model,compute,flipY,neg_y yn,Int.neg_mul,Int.mul_neg,Int.neg_neg,pair_neg n]
  · intro N S R x a y b A B T V U n yp bp tp vp u v en
    exact lift n yp bp tp vp u v en.1 en.2
  · intro p k hp N R x a y b xl xu yl yu vx vy
    have yp := Int.lt_of_lt_of_le (((pow_radix p).mul (pow_radix p)).mul (pow_radix k)).pos yl
    simp only [model,positive yp]
    exact allInputs p k hp x a y b xl xu yl yu vx vy

theorem result : model.Sharp := by
  refine ⟨laws.upper,fun A B _ pb lt => ?_⟩
  obtain ⟨P,w⟩ := sharp A B pb lt
  refine ⟨P,fun p hp => ?_⟩
  obtain ⟨x,a,y,b,xl,_,yl,_,vx,vy,xp,_,first,last,beat⟩ := w p hp
  let N := radix p
  let R := N*N
  have pr : Pow R := (pow_radix p).mul (pow_radix p)
  have yp := Int.lt_of_lt_of_le pr.pos yl
  have xh := Int.lt_of_lt_of_le pr.pos xl
  refine ⟨R,R,x,a,y,b,pr,pr,by omega,by omega,vx,vy,?_,?_⟩
  · simp only [Model.Fine,model,positive yp,posmag (Int.le_of_lt yp),
      posmag (Int.le_of_lt (Int.mul_pos xh pr.pos))]
    exact ⟨first,.inr last⟩
  · simp only [Model.Err,model,positive yp,posmag (Int.le_of_lt xp)]
    exact beat

#print axioms result
end Division.Away
