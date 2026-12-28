import ShortTotals
namespace Division.Short
open Binary
set_option maxHeartbeats 850000
variable {N T G R O x a y b t : Int} {two : Bool} {q : Trace}

def total (R a y b : Int) (q : Trace) := costP R y b q+costF R a q

structure Details (N T G R O x a y b : Int) (two : Bool) (q : Trace) : Prop where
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
  rough : total R a y b q ≤ 5*(G*G)+smallCost two (G*G)
  small : R+4*G ≤ x → 2*x ≤ 3*R →
    (G ≤ 2*mag a → total R a y b q ≤ 4*(G*G)+smallCost two (G*G)) ∧
    (2*mag a < G → 2*total R a y b q ≤ 9*(G*G)+2*smallCost two (G*G))
  close : x ≤ y →
    mag q.delta ≤ 3*(G*R) ∧ 2*total R a y b q ≤ 8*(G*G)+smallCost two (G*G) ∧
    (G ≤ 2*mag a → 2*total R a y b q ≤ 7*(G*G)+smallCost two (G*G))
  exactC : y=R → mag q.delta ≤ 3*(G*R) ∧ total R a y b q ≤ 4*(G*G)
  tx : q.t ≤ x
  half : x ≤ y → q.t ≤ R ∧ 2*mag (x*R-y*q.t) ≤ y*G

theorem details (two : Bool) (s : Scale N T G R O) (n : 16 ≤ N)
    (i : Input N G R x a) (j : Input N G R y b) :
    Details N T G R O x a y b two (run two N R x a y b) := by
  let q := run two N R x a y b
  have z := s.large n
  have xl := i.lo; have xu := i.hi; have yl := j.lo; have yu := j.hi
  have tr : Trial G R x y q.t := trial s xl xu yl yu j.gr rfl
  have rp := s.pu.pos; have gp := s.pg.pos
  have rr := Int.le_of_lt rp
  have gr := Int.le_of_lt gp
  have yp : 0 < y := by omega
  have cell := trialCell (t:=q.t) s xl (by omega) yl (by omega) rfl
  have tx : q.t ≤ x := by
    apply Int.le_of_mul_le_mul_right _ yp
    have m := Int.mul_le_mul_of_nonneg_left yl (show 0 ≤ x by omega)
    by_cases xy : x < y
    · exact quant_le (cell.1 xy) (factor (base i.gr)) m
    exact quant_le (cell.2 (by omega)) (factor i.gr) m
  have same {u : Int} (xy : y ≤ x) (g : 2*G ∣ u) (m : x*R=u*y) : y*q.t=x*R := by
    have c := cell.2 xy
    have f : 2*G*y ∣ x*R := by rw [m]; exact factor g
    have := quant_le c f (Int.le_refl _)
    have := quant_ge c f (Int.le_refl _)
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
  have l := tr.low s j
  have v : mag (term two N (b*q.t)) ≤ G*q.t := by cases two; exact l.1; exact l.2
  have yb := Int.mul_le_mul_of_nonneg_left (show y ≤ 2*R by omega) gr
  rw [Int.mul_left_comm] at yb
  have e := tr.error; rw [Int.mul_comm y G] at e
  have u := Int.mul_le_mul_of_nonneg_left tr.range.2 gr
  rw [Int.mul_left_comm] at u
  have m := Int.mul_le_mul_of_nonneg_left tr.sum gr
  rw [Int.mul_add,Int.mul_sub,Int.mul_left_comm G 3,Int.mul_left_comm G 2] at m
  have cx : mag (y*q.t-x*R) ≤ 2*(G*R) := by have := rng e; unfold mag; omega
  have cv : mag (y*q.t+term two N (b*q.t)-x*R) ≤ 3*(G*R) := by
    have := Int.mul_pos gp gp; have := rng e; have := rng v; unfold mag; omega
  have thin (b' : 2*(x*R) ≤ 3*(R*R)) : 2*mag (term two N (b*q.t)) ≤ 3*(G*R) := by
    have b₁ := Int.le_of_mul_le_mul_right (show 2*x*R ≤ 3*R*R by rw [Int.mul_assoc,Int.mul_assoc 3]; exact b') rp
    have b₂ := Int.mul_le_mul_of_nonneg_left (show 2*q.t ≤ 3*R by omega) gr
    rw [Int.mul_left_comm,Int.mul_left_comm G 3] at b₂; omega
  have xh := scaleSum rr xu
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 G] at xh
  have gx : 2*(G*R) ∣ x*R := by rw [← Int.mul_assoc]; exact factor i.gr
  have ba := scaleSum rr i.low
  rw [←magMul _ rr] at ba
  have wa : Word N (a*R) := by
    obtain ⟨d,u,v,b⟩ := i.fmt
    exact ⟨_,u.mul s.pu,factor v,by rw [magMul _ rr,←Int.mul_assoc]; exact scaleSum rr b⟩
  obtain ⟨ex,tot⟩ := totals (c:=q.c) (r:=q.v) (h:=q.h) (l:=q.l) (pi:=q.pi) (d:=q.d) (δ:=q.delta)
    (liftScale s) n (scaleSum rr xl) xh gx tr.below cx (Int.le_trans l.1 u)
    (Int.le_trans v u) cv thin wa ba rfl rfl rfl rfl rfl rfl
  have eq : y*q.t+b*q.t=q.t*(y+b) := by rw [Int.mul_add,Int.mul_comm y,Int.mul_comm b]
  have eq' : mag (y*q.t+b*q.t-q.h-q.l)+costs (a*R) q.l q.pi q.d q.delta=total R a y b q := by
    rw [eq]; rfl
  rw [eq'] at tot
  have g := last s n tr j tot.size (g:=q.g) rfl
  refine ⟨s,n,i,j,tr,ex,g.2.2,g.1,g.2.1,tot.size,tot.rough,?_,?_,?_,tx,half⟩
  · intro x4 xm
    have l₁ := scaleSum rr x4
    have l₂ := scaleSum rr xm
    rw [Int.add_mul,Int.mul_assoc] at l₁
    rw [Int.mul_assoc,Int.mul_assoc 3] at l₂
    have k := tot.small l₁ l₂
    rw [magMul _ rr,← Int.mul_assoc 2] at k
    exact ⟨fun a => k.1 (scaleSum rr a),fun a => k.2 (Int.mul_lt_mul_of_pos_right a rp)⟩
  · intro xy
    have h := half xy
    have bl := Int.mul_le_mul_of_nonneg_left h.1 gr
    have ce := h.2; rw [Int.mul_comm y G] at ce
    have k := tot.close (Int.le_trans l.1 bl) (by have := bounds (x*R-y*q.t); unfold mag; omega)
    rw [magMul _ rr,← Int.mul_assoc 2] at k
    exact ⟨k.1,k.2.1,fun a => k.2.2 (scaleSum rr a)⟩
  · intro y0
    exact tot.exactC (same (by omega) i.gr (by rw [y0]))
#print axioms details
end Division.Short
