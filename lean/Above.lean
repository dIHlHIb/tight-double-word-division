import Facts
namespace Division
open Binary
set_option linter.unusedVariables false
variable {N T G R O x a y b u : Int} {q : Trace}

theorem divideSelf (n : Prec N) (r : 0 < R) (w : Word N u) :
    divide N (u*R) R = u := by
  obtain ⟨p,_,v,c⟩ := divide_cell (x:=u*R) n r
  let d := step (N*R) (mag (u*R))
  have du : d ∣ u := by
    cases v with
    | inl h => change d = 1 at h; rw [h]; exact Int.one_dvd _
    | inr h =>
      change N*R*d ≤ 2*mag (u*R) at h
      rw [Int.mul_right_comm N R,magMul _ (Int.le_of_lt r),←Int.mul_assoc 2] at h
      exact w.grid n p (Int.le_of_mul_le_mul_right h r)
  have k : 0 < d*R := Int.mul_pos p.pos r
  have e := c.unique k (show Cell (d*R) (u*R) (u*R) from
    ⟨factor du,.inl (by rw [Int.sub_self,show mag 0=0 by rfl]; omega)⟩)
  exact Int.eq_of_mul_eq_mul_right (by omega : R ≠ 0) e

theorem shiftWord (p : Pow R) (w : Word N u) : Word N (u*R) := by
  obtain ⟨d,k,l,h⟩ := w
  refine ⟨_,k.mul p,factor l,?_⟩
  rw [magMul _ (Int.le_of_lt p.pos),←Int.mul_assoc]; exact scaleSum (Int.le_of_lt p.pos) h

theorem Facts.unit (f : Facts N T G R O x a R b q) (h : x < R+4*G) :
    Safe G R x a R b q := by
  have z := f.s.large f.n
  have r := f.s.pu.pos
  have tr := f.tr
  have w : Word N x := by have := rounded f.s.n (x+a); rw [f.i.valid] at this; exact this
  have t : q.t = x := by rw [f.runEq]; exact divideSelf f.s.n r w
  have e : 2*mag (x*R-R*q.t) ≤ 0*G := by rw [t,Int.mul_comm R x,Int.sub_self]; simp [mag]
  have hi : x ≤ R+2*G := by
    by_cases k : R+2*G < x
    · have := Int.le_of_dvd (show 0 < x-(R+2*G) by omega)
        (Int.dvd_sub f.i.gr (Int.dvd_add (dc (by decide : (2:Int) ∣ 8) f.s.du) (Int.dvd_refl _)))
      omega
    omega
  have d := (f.budget e).2.1
  have wδ : Word N q.delta := by rw [f.runEq]; exact rounded f.s.n _
  have g : q.g=q.delta := by
    have hl : divide N (q.delta*R) R = q.g := by rw [f.runEq]; rfl
    rw [←hl,divideSelf f.s.n r wδ]
  have m := f.pc; have := f.fc
  refine f.ok (i:=9) (j:=0) (k:=4*R+12*G) (by omega) ?_ ?_ (aboveUnit f.s.pg.pos z.2.2.1 f.i.sum)
  · unfold costH; rw [g,Int.mul_comm R q.delta,Int.sub_self]; simp [mag]
  · exact Int.le_trans d (scaleSum (by omega) (by omega))

theorem Facts.diag (f : Facts N T G R O x a x b q) (h : x < R+4*G) :
    Safe G R x a x b q := by
  have z := f.s.large f.n
  have l := f.i.lo
  have t : q.t = R := by
    have w : Word N R := ⟨G,f.s.pg,base f.s.du,by rw [f.s.gu]; unfold mag; omega⟩
    have v : divide N (x*R) x = q.t := by rw [f.runEq]; rfl
    rw [←v,Int.mul_comm x R]; exact divideSelf f.s.n (by omega) w
  have e : 2*mag (x*R-x*q.t) ≤ 0*G := by rw [t,Int.sub_self]; simp [mag]
  have u := (f.budget e).2.1
  have w : Word N x := by have := rounded f.s.n (x+a); rw [f.i.valid] at this; exact this
  have c : rn N (x*q.t)=q.c := by rw [f.runEq]; rfl
  rw [t,(shiftWord f.s.pu w).fix f.s.n] at c
  have v := f.rv
  rw [t,(shiftWord f.s.pu f.j.fmt).fix f.s.n] at v
  have d : q.e=x*q.t-q.c := by rw [f.runEq]; rfl
  rw [t,c,Int.sub_self] at d
  have sf : fast N q.c q.v = (q.s,q.f) := by rw [f.runEq]; rfl
  have hl : fast N q.s (rn N (q.f+q.e)) = (q.h,q.l) := by rw [f.runEq]; rfl
  have fw : Word N q.f := by rw [f.runEq]; exact rounded f.s.n _
  rw [d,Int.add_zero,fw.fix f.s.n] at hl
  have cs := shiftWord f.s.pu w
  have vs := shiftWord f.s.pu f.j.fmt
  have m := f.j.low
  have b' : mag (b*R) ≤ mag (x*R) := by
    rw [magMul _ (by omega : 0 ≤ R), magMul _ (by omega : 0 ≤ R)]
    exact scaleSum (by omega) (by have := bounds x; omega)
  have a' := fast_sum f.s.n cs vs b'
  rw [c,v,sf] at a'; dsimp only at a'
  have sw : Word N q.s := by rw [f.runEq]; exact rounded f.s.n _
  have rs : rn N (q.c+q.v) = q.s := congrArg Prod.fst sf
  have ns := nearest f.s.n (Word.zero f.s.n) (q.c+q.v)
  rw [rs,Int.sub_zero] at ns
  have cf : mag q.f ≤ mag (q.v) := by
    rw [c] at cs
    have j := nearest f.s.n cs (q.c+q.v)
    rw [rs,show q.c+q.v-q.s=q.f by omega,show q.c+q.v-q.c=q.v by omega] at j
    exact j
  have a1 := scaleSum (show 0 ≤ R by omega) (show 3*mag b ≤ x by omega)
  rw [Int.mul_assoc,←magMul _ (by omega : 0 ≤ R),c,v] at a1
  have a2 := fast_sum f.s.n sw fw (by
    have := bounds q.f; have := bounds q.v; have := bounds q.s; omega)
  rw [hl] at a2; dsimp only at a2
  have pc : costP R x b q = 0 := by
    unfold costP; rw [t,Int.mul_comm,Int.add_mul,c,v,show q.c+q.v-q.h-q.l=0 by omega]; rfl
  have ux : x ≤ R+2*G := by
    have k := dc (by decide : (2:Int) ∣ 8) f.s.du
    have := Binary.small (Int.dvd_sub (Int.dvd_sub f.i.gr k) (Int.dvd_refl (2*G)))
    by_cases d : x = R
    · omega
    have := this (by omega) (by omega); omega
  refine f.ok (i:=6) (j:=2) (k:=4*R+8*G) (by have := f.fc; omega) f.hc ?_
    (diagonal f.s.pg.pos z.2.2.1 l ux f.i.sum)
  exact Int.le_trans u (scaleSum (by omega) (by omega))

theorem Facts.above (f : Facts N T G R O x a y b q) (yx : y ≤ x) :
    Safe G R x a y b q := by
  have z := f.s.large f.n
  have tr := f.tr
  have yl := f.j.lo
  have yu := f.j.hi
  have g := f.s.pg.pos
  have r := f.s.pu.pos
  have d2 := dc (by decide : (2:Int) ∣ 8) f.s.du
  by_cases l : x < R+4*G
  · by_cases h : y=R
    · subst y; exact f.unit l
    have i := Int.le_of_dvd (show 0 < y-R by omega) (Int.dvd_sub f.j.gr d2)
    have t := Binary.small (Int.dvd_sub f.i.gr f.j.gr) (by omega) (by omega)
    have eq : y=x := by omega
    subst y; exact f.diag l
  have er := tr.error
  have e : 2*mag (x*R-y*q.t) ≤ 2*y*G := by rw [Int.mul_assoc]; omega
  have bnd := f.budget e
  have yt : y+q.t ≤ R+x+2*G := by
    have m := Int.mul_nonneg (show 0 ≤ y-R by omega) (show 0 ≤ q.t-R by have := tr.full yx; omega)
    have j := scaleSum (Int.le_of_lt g) yu
    have i := rng er; have gp := Int.mul_pos g g
    apply Int.le_of_mul_le_mul_right _ r
    (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
            Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
            Int.mul_left_comm, Int.mul_comm] at * <;>
          (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
            Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
            Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
            Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
            Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
            Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
            Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
            Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
            Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
            Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
            Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
            Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
            Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
            Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
            Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
            Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
            Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
            Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
            Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
            Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
            Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
  have a0 := rng f.i.low
  have pc := f.pc
  have mg (i k : Int) := aboveMargin (i:=i) (k:=k) g z.2.2.1 yl yx (X:=x+a) (by omega) (by omega)
  by_cases b' : Ordinary G R a (b*q.t)
  · have := f.dep b'
    refine f.ok (i:=7) (k:=4*R+2*x+12*G) (by omega) f.hc ?_ (mg _ _ (.inl (by omega)) (by omega))
    exact Int.le_trans bnd.2.1 (scaleSum (by omega) (by omega))
  have small' := bnd.2.2 b'
  have x0 := tr.full yx
  have dt : 2*mag q.delta ≤ (3*R+2*x+12*G)*G := by
    cases small' with
    | inl u => exact Int.le_trans u.2 (scaleSum (by omega) (by omega))
    | inr u => exact Int.le_trans u.2 (scaleSum (by omega) (by omega))
  by_cases u : 4*x ≤ 5*R
  · have bj : mag (q.pi+q.d) ≤ 3*(G*R) := by
      have h : 2*mag (q.pi+q.d) ≤ (3*R+2*x+8*G)*G := by
        cases small' with
        | inl v => exact Int.le_trans v.1 (scaleSum (by omega) (by omega))
        | inr v => exact Int.le_trans v.1 (scaleSum (by omega) (by omega))
      have := scaleSum (Int.le_of_lt g) (show 3*R+2*x+8*G ≤ 6*R by omega)
      rw [Int.mul_assoc,Int.mul_comm R G] at this; omega
    have := f.exc (by omega) bj
    exact f.ok (i:=8) (by omega) f.hc dt (mg _ _ (.inr (.inl (by omega))) (by omega))
  have x5 : 5*R+8*G ≤ 4*x := by
    have xv : 8*G ∣ 4*x := by
      rw [show 8*G=4*(2*G) by omega,Int.mul_comm 4 (2*G),Int.mul_comm 4 x]
      exact factor f.i.gr
    have := Int.le_of_dvd (show 0 < 4*x-5*R by omega) (Int.dvd_sub xv (dm f.s.du 5)); omega
  exact f.ok (i:=9) (by have := f.fc; omega) f.hc dt (mg _ _ (.inr (.inr (by omega))) (by omega))
#print axioms Facts.above
end Division
