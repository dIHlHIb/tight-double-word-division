import Correction
open Binary
namespace Division
set_option linter.unusedVariables false
variable {N T G R O x y d u g t : Int}

theorem magMul (x : Int) {y : Int} (hy : 0 ≤ y) : mag (x*y) = mag x*y := by
  by_cases h : 0 ≤ x
  · rw [posmag (Int.mul_nonneg h hy),posmag h]
  · have := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 0) hy
    rw [Int.zero_mul] at this
    rw [show mag x = -x by unfold mag; omega,Int.neg_mul]
    unfold mag; omega

theorem divBound (n : Prec N) (p : 0 < y) (a : Pow d)
    (h : mag x ≤ N*y*d) (r : divide N x y = g) :
    2*mag (y*g-x) ≤ d*y ∧ mag g ≤ N*d := by
  obtain ⟨q,m,f,c⟩ := divide_cell (x:=x) n p
  rw [r] at c
  let j := step (N*y) (mag x)
  have i := a.pos; have k := Int.mul_pos n.pos p
  have e := q.pos
  by_cases w : mag x = N*y*d
  · have j2 : j = 2*d := gapDiv k a.twice
      (by rw [Int.mul_left_comm]; omega) (by
        have := Int.mul_pos k i
        rw [Int.mul_left_comm]; omega)
    change Cell (j*y) x (g*y) at c
    rw [j2] at c
    have t : 2*d ∣ N*d := factor n.even
    have r' : 2*d*y ∣ x := by
      apply ofAbsD; rw [w,Int.mul_right_comm N y d]; exact factor t
    have b := Int.mul_pos a.twice.pos p
    have z := c.unique b (show Cell (2*d*y) x x from
      ⟨r',.inl (by rw [Int.sub_self,show mag 0 = 0 by rfl]; omega)⟩)
    rw [Int.mul_comm y g,z,Int.sub_self,show mag 0 = 0 by rfl]
    rw [←z,magMul g (Int.le_of_lt p),Int.mul_right_comm N y d] at w
    have := Int.mul_pos i p
    exact ⟨by omega,Int.le_of_mul_le_mul_right (by rw [w]; exact Int.le_refl _) p⟩
  have jd : j ∣ d := by
    cases q.cases a with
    | inl t => exact t
    | inr t =>
      have b := Int.le_of_dvd e t
      have := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt k)
      rw [Int.mul_left_comm] at this; omega
  have b := Int.mul_le_mul_of_nonneg_right (Int.le_of_dvd i jd) (Int.le_of_lt p)
  change j*y ≤ _ at b
  change Cell (j*y) x (g*y) at c
  have gv := factor (c:=y) (Int.dvd_trans jd (times d N))
  rw [Int.mul_right_comm N y d] at h
  have := bounds x
  have bu := quant_le c gv (by omega)
  have bl := quant_ge c (Int.dvd_neg.mpr gv) (by omega)
  have l := c.2
  constructor
  · rw [Int.mul_comm y g]; have := bounds (x-g*y); unfold mag; omega
  · apply Int.le_of_mul_le_mul_right _ p
    rw [←magMul g (Int.le_of_lt p)]; unfold mag; omega

theorem last (s : Scale N T G R O) (n : 16 ≤ N)
    {b : Int} (tr : Trial G R x y t) (j : Input N G R y b)
    (h : mag u ≤ 4*(G*R)) (r : divide N (u*R) y = g) :
    mag (y*g-u*R) ≤ 2*y*(G*G) ∧
    (mag u ≤ 2*G*y → mag (y*g-u*R) ≤ y*(G*G)) ∧
    (fast N (t*R) g).1 + (fast N (t*R) g).2 = t*R+g := by
  have z := s.large n
  have yp : 0 < y := by have := j.lo; omega
  have p := Int.le_of_lt s.pu.pos
  have k := liftScale s
  have l := Int.mul_le_mul_of_nonneg_left j.lo (Int.le_of_lt s.pg.pos)
  have m (i : Int) : N*y*(i*(G*G)) = i*(G*y)*R := by
    rw [Int.mul_left_comm (N*y) i,Int.mul_right_comm N y, k.gu]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have hi := Int.mul_le_mul_of_nonneg_right (show mag u ≤ 4*(G*y) by omega) p
  rw [←magMul u p,←m 4] at hi
  obtain ⟨e,f⟩ := divBound s.n yp (p4 k.pg) hi r
  rw [Int.mul_assoc,Int.mul_comm (G*G) y] at e
  rw [scale_mul 4 k.gu] at f
  refine ⟨by rw [Int.mul_assoc]; omega,?_,?_⟩
  · intro low'
    rw [Int.mul_assoc] at low'
    have b := Int.mul_le_mul_of_nonneg_right low' p
    rw [←magMul u p,←m 2] at b
    have d := (divBound s.n yp k.pg.twice b r).1
    rw [Int.mul_assoc,Int.mul_comm (G*G) y] at d; omega
  · have dg := factor (c:=R) tr.grid
    have w : Word N (t*R) := by
      have tl := tr.range
      have tp := Int.mul_nonneg (show 0 ≤ t by omega) p
      by_cases l : t ≤ R
      · exact ⟨_,k.pu,dg,by rw [k.uo,posmag tp]; exact Int.mul_le_mul_of_nonneg_right l p⟩
      have m' := (tr.full (by by_cases q : x < y; have := tr.half q; omega; omega)).2
      refine ⟨_,k.pu.twice,by rw [←Int.mul_assoc]; exact factor m',?_⟩
      rw [posmag tp,scale_mul 2 k.uo,←Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right tl.2 p
    have wg : Word N g := by
      obtain ⟨a,b,_,d⟩ := divide_cell (x:=u*R) s.n yp
      rw [r] at d
      have dg := cancelGrid yp d.1
      have v := bounds (u*R)
      rw [Int.mul_right_comm] at b
      have bu := quant_le d (factor (c:=y) (times (step (N*y) (mag (u*R))) N)) (by omega)
      have bl := quant_ge d (Int.dvd_neg.mpr (factor (c:=y) (times (step (N*y) (mag (u*R))) N))) (by omega)
      refine ⟨_,a,dg,Int.le_of_mul_le_mul_right ?_ yp⟩
      rw [←magMul g (Int.le_of_lt yp)]; have := bounds (g*y); omega
    apply fast_sum s.n w wg
    have l := Int.mul_le_mul_of_nonneg_right tr.range.1 p
    rw [Int.mul_assoc] at l
    have := k.large n; have := bounds (t*R); omega
#print axioms last
end Division
