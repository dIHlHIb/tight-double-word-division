import AwayAdjust
import ShortMargins
namespace Division.Away
open Binary
set_option maxHeartbeats 850000
variable {N T G R O x a y b t : Int} {q : Trace}

def total (R a y b : Int) (q : Trace) := costP R y b q+costF R a q

structure Details (N T G R O x a y b : Int) (q : Trace) : Prop where
  s : Scale N T G R O
  n : 16 ≤ N
  i : Input N G R x a
  j : Input N G R y b
  tr : Trial G R x y q.t
  pi : q.pi=x*R-q.h
  out : q.z+q.w=q.t*R+q.g
  hc : costH R y q ≤ 2*y*(G*G)
  ht : mag q.delta ≤ 2*G*y → costH R y q ≤ y*(G*G)
  size : mag q.delta ≤ 4*(G*R)
  joint : total R a y b q ≤ 4*(G*G)
  close : x ≤ y → mag q.delta ≤ 3*(G*R)
  edge : x ≤ y → x=R → 0 ≤ a →
    2*total R a y b q ≤ 7*(G*G) ∨ 2*mag q.delta ≤ 5*(G*R)
  unit : y=R → mag q.delta ≤ 3*(G*R)
  same : x=y → mag q.delta ≤ 2*(G*R)
  tx : q.t ≤ x
  half : x ≤ y → q.t ≤ R ∧ 2*mag (x*R-y*q.t) ≤ y*G

theorem details (s : Scale N T G R O) (n : 16 ≤ N)
    (i : Input N G R x a) (j : Input N G R y b) :
    Details N T G R O x a y b (run N R x a y b) := by
  let q := run N R x a y b
  have z := s.large n
  have xl := i.lo; have xu := i.hi; have yl := j.lo; have yu := j.hi
  have tr : Trial G R x y q.t := trial s xl xu yl yu j.gr rfl
  have rp := s.pu.pos; have gp := s.pg.pos
  have rr := Int.le_of_lt rp
  have gr := Int.le_of_lt gp
  have yp : 0 < y := by omega
  have cell := trialGrid (t:=q.t) s xl (by omega) yl (by omega) rfl
  have tx : q.t ≤ x := by
    apply Int.le_of_mul_le_mul_right _ yp
    have m := Int.mul_le_mul_of_nonneg_left yl (show 0 ≤ x by omega)
    by_cases xy : x < y
    · exact grid_le (cell.1 xy) (factor (base i.gr)) m
    exact grid_le (cell.2 (by omega)) (factor i.gr) m
  have same {u : Int} (xy : y ≤ x) (g : 2*G ∣ u) (m : x*R=u*y) : y*q.t=x*R := by
    have c := cell.2 xy
    have f : 2*G*y ∣ x*R := by rw [m]; exact factor g
    have := grid_le c f (Int.le_refl _)
    have := grid_ge c f (Int.le_refl _)
    rw [Int.mul_comm]; omega
  have half : x ≤ y → q.t ≤ R ∧ 2*mag (x*R-y*q.t) ≤ y*G := by
    intro xy
    by_cases h : x < y
    · exact tr.half h
    have m := same (u:=R) (by omega) (dc (by decide : (2:Int) ∣ 8) s.du)
      (by rw [show y=x by omega,Int.mul_comm])
    have := Int.mul_pos yp gp
    have eq := Int.eq_of_mul_eq_mul_left (by omega : y ≠ 0)
      (show y*q.t=y*R by rw [m,show y=x by omega])
    rw [m,Int.sub_self,show mag 0 = 0 by rfl]; omega
  have l := trialLow s tr j
  have v : mag q.v ≤ G*q.t := l.2
  have yb := Int.mul_le_mul_of_nonneg_left (show y ≤ 2*R by omega) gr
  rw [Int.mul_left_comm] at yb
  have e := tr.error; rw [Int.mul_comm y G] at e
  have u := Int.mul_le_mul_of_nonneg_left tr.range.2 gr
  rw [Int.mul_left_comm] at u
  have m := Int.mul_le_mul_of_nonneg_left tr.sum gr
  rw [Int.mul_add,Int.mul_sub,Int.mul_left_comm G 3,Int.mul_left_comm G 2] at m
  have small := Int.mul_lt_mul_of_pos_left (show q.t < 2*R by omega) gp
  rw [Int.mul_left_comm] at small
  have y' := Int.mul_lt_mul_of_pos_right (show y < 2*R by omega) gp
  rw [Int.mul_assoc,Int.mul_comm R G] at y'
  have cx : mag (x*R-y*q.t) < 2*(G*R) := by rw [Int.mul_comm G y] at e; omega
  have cv : mag (y*q.t+q.v-x*R) ≤ 3*(G*R)-2*(G*G) := by
    have := rng e; have := rng v; unfold mag; omega
  have cl : R*R-G*R ≤ y*q.t := by
    by_cases k : x < y
    · have d := (half (by omega)).2
      have := bounds (x*R-y*q.t)
      have := scaleSum rr xl; omega
    have := Int.mul_le_mul_of_nonneg_left (tr.full (by omega)).1 (Int.le_of_lt yp)
    have := scaleSum rr yl; have := Int.mul_pos gp rp; omega
  have xh := scaleSum rr xu
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 G] at xh
  have gx : 2*(G*R) ∣ x*R := by rw [← Int.mul_assoc]; exact factor i.gr
  have ba := scaleSum rr i.low
  rw [←magMul _ rr] at ba
  have cg : 2*(G*G) ∣ y*q.t := by rw [←Int.mul_assoc]; exact mulGrid j.gr tr.grid
  have prod := product (v:=q.v) (c:=q.c) (e:=q.e) (t:=q.s) (f:=q.f) (h:=q.h) (l:=q.l)
    (liftScale s) n (scaleSum rr xl) xh (Int.le_of_lt tr.below) gx cl cx cg
    (Int.le_trans l.1 u) rfl (Int.lt_of_le_of_lt v small) cv rfl rfl rfl rfl
  have ad := adjust (pi:=q.pi) (d:=q.d) (δ:=q.delta) (liftScale s) n prod ba gx rfl rfl rfl
  have eq : y*q.t+b*q.t=q.t*(y+b) := by rw [Int.mul_add,Int.mul_comm y,Int.mul_comm b]
  have eq' : mag (q.h+q.l-y*q.t-b*q.t)+costs (a*R) q.l q.pi q.d q.delta=total R a y b q := by
    unfold total costP costF
    rw [←eq,show y*q.t+b*q.t-q.h-q.l = -(q.h+q.l-y*q.t-b*q.t) by omega,Units.mag_neg]
  have g := last s n tr j ad.corr.bδ (g:=q.g) rfl
  have close (xy : x ≤ y) : mag (y*q.t+q.v-x*R) ≤ 2*(G*R) := by
    have tx' := Int.mul_le_mul_of_nonneg_left (half xy).1 gr
    have e' := (half xy).2; have := bounds (x*R-y*q.t)
    have := rng v; unfold mag; omega
  refine ⟨s,n,i,j,tr,ad.pi_eq,g.2.2,g.1,g.2.1,ad.corr.bδ,eq' ▸ ad.total,
    fun xy => ad.close (close xy),?_,?_,?_,tx,half⟩
  · intro xy xx ap
    have d := ad.edge (close xy) (by rw [xx]) (Int.mul_nonneg ap rr)
    rw [eq'] at d; exact d
  · intro y0
    apply ad.close
    rw [same (by omega) i.gr (by rw [y0]),show x*R+q.v-x*R=q.v by omega]
    omega
  · intro eq
    have f := same (u:=R) (by omega) (dc (by decide : (2:Int) ∣ 8) s.du)
      (by rw [eq,Int.mul_comm])
    exact ad.same f (Int.le_trans v (Int.mul_le_mul_of_nonneg_left (half (by omega)).1 gr))
#print axioms details
end Division.Away
